import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,62,26⟩
def factors := Factors.ofNum 4275 5201 4442

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d346b0ea93fffca00d346b0ea93fffca0000000000000000000d546b0ea93fffca00d546b0ea93fffca0000000000000000000d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨53,65538,0xd5d1d25c728e34a000000000000000000000000000000000000d72f73454039cbc000000000000000000000000000000000000d761fdc3f350af700d90ee885d1037cb00d507437628d5f1b00d96998fefe13ab000d55f8934adff1ee00d9e21fb231e6b0100d5d254124fc457c00db408a8e1989b5b00d731161cd5d79fe00dba24019760e0e000d76e1dc51f6a3f900dbbdceb1c1d59ad00d1e462ef421730c000000000000000000000000000000000000d72343c2031cf2a000000000000000000000000000000000000d77b3d485da7d44000000000000000000000000000000000000d7b9415e44e76a700d5774c45d8184af00d5496aa69c5ba1500d5f4e392e585a9600d5b7c412321250400d74dc737508c4ba00d723961c01b6b9b00d7bb3b3e545967a00d77d511e3c128c600d91f4148ae1089900d7c8a6c1c1f6a0100d91e7e63e8fd3a400d306e566dcfa090⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨150,65538,0xd79fee60fa4235a00d7574a54e061cf900d7c48f15118459c00d77292968c583a600d7d96ec26333ae700d77899a9593d40d00d7cbcb3e69920a000d7548d4d8e29d3e00d768514fd25225a00d576739c61fa1e500d36b315298cbe5d00cf7b7fbc64c00b0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69008,0xd5ee3c622c4ea0400d5f4e62994680c000d5f946781fb941600d52bcb3e62812ac00d543df3b9255e3c00d5519763b94e07000cf6976cedbd6d0d00d18a4cc081005b700d1fe36c5f7854c700db86cf7a85ed2a000d75607d83ab77dc00db693fa7214e92300d7375f3ccc2dba200db36907731ce62c00d5fc41ba0d1fe1500d9da042344c2a5800d55a4c140e0feed00d9129ebb728476000d32293c2bb0a60300d36d9a8df7d1a8700c97c37a8d87927800d5eb269803ec08800d5f1d05f6c0574200d5f630adf756a9900d5297507af0fa1700d5418904dee45a800d54f412d05dc7dc00cf5e9c1b43283cd00d184df66b4a911700d1f8c96c2b2e02700d914a36fdbf56c200d7541747ed26c3c00d90078f5047413400d73594090e3c19100d7ba322f2263ac500d5f92befe4bd49800d752c2daf7e493900d557f5dd5a9e65900d588f2a7215c71c00d31fdd15d4debb400cfe372690fcc2ad00c9651216dbace3b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨616,76210,0xd3e9b1cbe80c08900d3f0ae19092586f0000000000000000000d302363bae63e9400d316429634deb680000000000000000000cd0636886145d0000cf034af683fe26500d9fee27c7f8310e00d5afb1953ea019600d9a952a50a09dfc00d56019312fef1bc00d944215e35356e000d3f57ebd380634400d7afd11a0f3737c00d3236c585403b9000d5a28c2c5c9390400cf69d9558dbea7a00cdfde8ab61489aa00c5c416e01dd47980000000000000000000d3e2b00e25613e000d3e9a339815da1c0000000000000000000d1fa8c56dca268700d3113a8b31c18c60000000000000000000cbe40677a1e821700cdf0b6aee47ba2500d76c150e534b9ab00d5aa7ed75b1c97a00d73043dd6ce2ae000d55ba618cccec1c00d5d1188e07ee1ac00d3ee6da4fb3e95000d53728726e67c4100d31e5515e0bb2ee00d32e7416fb8637800cf5e66c2a270d3f00cb6381f196b0daf00c56d8733ca305c8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨489,81417,0xd1975ca9788d250000000000000000000000000000000000000cf86f97ff4a3e5e000000000000000000000000000000000000c9b6e97d97428f400d7ffe45a52ade6900d3a61f163e9d39100d78d82d92959bf800d33fc0afa5c236700d7165848836398d00d19c9b62e2ba18200d54db948b01a04300cfa2811ace7b8d500d314cecc01b4feb00cb84cce81429b2700cb343181fa5ab8800c1c2ace487d112b000000000000000000000000000000000000d18c9f53d353a61000000000000000000000000000000000000cf78bab62734bf6000000000000000000000000000000000000c9845e2640493fa00d56e745395b48e000d39d71c79936a9000d51dd955ef99d5400d3389a7ba2da76300d391a98f687db2a00d191ce1b9c4a8bb00d1e438fa09d9d8f00cf93f0cb12b7a1c00cf93c419bac298b00cb68ae65ffde70a00c7b20801aa8ee1400c1692afbd7be48d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨433,85643,0xd334a53267afbf000d1503e6f59464eb00d1c88fa6fafe0af00cfde909b27b65ae00d12b5e3fab7446b00cf199dbb33cda3f00cf493489bfd624a00cbed8b6ecaa76fb00cbd9b44d3efeb5400c73498e376a5dd100c3eab960d148a5700bd2d4c3aabd42a0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,89467,0xcb4b2f85609ce2100cb5526a24acc6b000cb5bb221c8d058700c7ae37e0ee6cf1c00c7f40230d939aa900c90de315fbcc22a7abfe8e822acb228600c321d288f927e4200c38159d1cb8a38500d32e2d62cde565600cde017af19bd0cf00d1a6107670a866d00cd4395e770dfed800d1008909d9b36b600cb6027a33650f3b00cdfa5b43eba9f3900c91a8102e4d613c00cb2fda5b999eaaa00c3bbd0a839e1e4a00c30994cbd27b37900b9b761ca095c00500cb4c007b901e4cf00cb55f7987a4dd5d00cb5c8317f851c3400c7afbcf6c9bdb5000c7f58746b48a6dd00c90ea5a0e9748447abff21ab0c58e6f600c323557bbfbf3a600c382dcc492218ea00d1854741a07c0f000cde117f1ab2f89000d11185424b8cec000cd44451ccf497b000cf4e38701d4e47100cb60f89965d25e900cd4d3ad366011e500c91b438dd27e75500c9994f9acd0edfe00c3bd539b00793af00c161f5dd5b9d64900b9bbca7d178036c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,92295,0xc792de35b93f13300c79e540b24d9d0e0000000000000000000c50f115e30dcb6f00c53797470954ff10000000000000000000bd9ea04320ac1fd00bf90153af80082400cf87bab778b423100cb3346b347573c600cf0945e6498639900c99131dfe87dbd500cd38c74a6c8c21e00c7a64d91b5f1a9000cb3171d8a7665d100c55295937386f8f00c78c9beb7ddef8d00c1193ff231276cf00bf73089e1c4af1b00b7256583d06d4ed0000000000000000000c794979607244eb00c7a012407f4ffb60000000000000000000c5103ece8ad633800c538d4501cd0aed0000000000000000000bd9bfe415dfaf2400bf911d05d8f614000cdf9c0fcb1954e500cb3490a234b002d00cd589d11f123c4500c992dde0428921f00cb9825daf86aca800c7a80f11db7ac0b00c991bbd4633ed9600c553dc822ad235800c708303e1a8b0a700c119e8505d72dbc00bdf2162d1fc3cd200b715b7cef8310a4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨462,93503,0xc3f17bdbb914aea000000000000000000000000000000000000c16a9c277a3e891000000000000000000000000000000000000bb62c3c2eaf52f600cbe1b19ce068cfb00c777d33f1f75c8e00cb429419e8cd96600c5e5b2141ab36e400c979927db5f8e6800c3fc622b7c5465400c77196ca932eecf00c1957e5b67eae9400c3e8247689a92e900bd31abe2ae6373d00bbcac0375775c4900b3509439d9b1796000000000000000000000000000000000000c3fe1143468896f000000000000000000000000000000000000c175771a6eaf7c3000000000000000000000000000000000000bb758fb5f978ffd00cf11558d08c6f9500c780a4c2bf619b100cd6e1724077c91900c5f116017ba1a5100cbac80883aeca1600c5048039501847600c9a37129965959400c1a073d6bdaa39600c714fe50d37564500bd3c4507332be5400bf0450ba673cefb00b348fe064d3989e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨970,93949,0xcb4a3b31959e09300c3d948aec37e0f500c9b8134d41b5dcc00c330ad72c6d0afb00c7ff53bcf37f87a00c13d30a0d32fd5300c5ec5e2b996132000bdeb52ab08b30be00c3360c3a88cd08500b946700fb61b5c600bb2366e289d5cab00af8920b9cd2ba9e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨591,99677,0xbd9224affa9965300bd9ee7780a64ee700bda748ff5fb5b0500b9ec1e398fea06d00bb1be64d83a51ac00bb3175ee83d6daf00b34f63df999c74200b5548d608b9bfe300b5be04f8bc2f7dd00c709ccc71188f3300c16c3349efe487e00c54d7384d96c26100bfb83d13efd61bd00c36b8bc76ce5bb900bdacfebb5a92d7800c146878eab9e40800bb3f247d82fcf4500bd7b06d6060287100b5fe90f2ba698cb00b5836584bad8ffb00ad2485caa22fba4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100798,0xb9f0bd74d5c086400b9fee860b2817130000000000000000000b742d9df6b794e000b76fd1fc01cd0160000000000000000000b10599ba0e4cbff00b1da9bc543d418e00c34ad16ee350d0500bdbccacca0b3f6200c19b33d7a4cc51700bd0ad03ecab2bb600bfbf6d9bce1d44f00bb04630adeb07f600bd99a6b640cd07700b78dbe2def3ecee00bb0228dae5c1ca300b348e6a08798a8e00b3013ff39267f8800a9628a564e8b531⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,100952,0xb73cb29598c2220000000000000000000000000000000000000b3bc9ffaf244cdc000000000000000000000000000000000000adb7e78580cc5e300bf9a52a20f6fb7d00bb11912586e522a00bdfe3b8d81972d000b948e04a6fd7db600bd1708893fa7d2d00b7436cb4f8885ab00bb020423240c54300b3ed55c18033c9800b747f8dba14eb2b00af6cc672148a7de00af378b947e9bc5b00a58bb72787a1983⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,101176,0xbd025ddc149117a00b7551ee4cd76f5100bb40511f821385400b598a97fff8a4c400b95c2e2f3661d7600b38e016e534448a00b73bef670bfe83f00b1221c713e46c1000b37bd9d2fa34e6e00ab689dfea95ab8c00ab60a032870e7a500a188c15e7c43279⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,102299,0xafbead079989d7800afccc27eb7a34fb00afd602762345df700ad0a0b324074eda00ad331137307edb300ad4a711f76310ee7aa551585f3edfe9e00a7609b04c70198500a7d03cb5292a77b00b946b8c4d0cec1800b3a8c8f735e06db00b78f7bfafce8b5500b1f4ac7c3da2bfb00b5a8e06a881039600afdc4fbdbe315f900b37436b3c90c3e200ad59464bc06ec8700afa38f5dfc1f5bc00a90a473ede8d04c00a79dbf6b5084386009f208a744cdc098⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,103210,0xad136acab92b48400ad1b44abae9d9640000000000000000000a95c73f9752d70e00a98d25cc113cb600000000000000000000a317022480a293e00a3f0d55193d4b8f00b59277e6175bfbc00b102bd1f60b7c1f00b3e89ab4e6560cb00af2f2763d3969e000b30386c50b1802200ad20bc2db795aaf00afcf6a7270e659b00a9ad8d0b9951baa00ad1bdc239c3134900a558a080116079800a51898cf61d7163009b74dab44fd9c17⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨348,103307,0xa95ea4cb631bceb000000000000000000000000000000000000a5e048d894c5f740000000000000000000000000000000000009fd945ae6ab2c0a00b1f18b7ff294f1500ad3d8c978df753700b12e472b30186ee00ab74f6f6ebd518c00af42e88d98a9cd300a9661a07cf455c300ad237358b0b9f1500a70a7c62073ec0000a96982bb41e620700a181d1384af2c5e00a158ecced35277b0097a636827ff4e2a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103473,0xaf385b2e581753300a98b1e93109785b00ad7aacfcdb70c7c00a7ced6bd4d95d3200ab92797cd85258400a5b8c11fd0ad85000a96539a0c61f4ae00a33a7fb35d3671400a5a54173df60746009d85f3913344510009d8a47a1dc7eed900938ad627a892a22⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104176,0xa1f4da08193142200a301e440b21067c00a306dfb754f2b2c009f2c69535bc0112009f574e2cf4dad5e009f6f8de0852cdb400977337b35c6398e00999a487a0f0b2f9009b056ca7c6a5eca00ab84323fb0b8d6e00a5e9b712ee841f500a9d23f9d941440900a51b8046871e83600a7e7ff15a833fab00a30a2c5e330efa000a5a5b4396eec3f3009f7ecb1d955906f00a1da391d9408348009b291f20abe50f70099ad34dffa6019f009124be8d3e5eed3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104449,0x9f37481136e8687009f3fc5cbdfcfb8c00000000000000000009b8edfdad3b1f13009bc303b31fa7f970000000000000000000953920caea3c34c009725465900b1aed00a7d61531635a4a400a3282e8ac00fcf300a71a2d6708f64f600a1575529014d32000a5295426207aa66009f459849919a1de00a3081fca9d3718b009be52799ad3153a009f44e709729acef00978bd5e16368d7e0097293f0b59fb56b008d84499b597d20d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103890,0x9b80b68057ffbc400000000000000000000000000000000000099065b8a6877a1b00000000000000000000000000000000000091b7c1df8536b1c00a51710c80709ff3009f5fe20df3a701a00a350c99f6083adf009d9a9ce8126866c00a165e52747b79c0009b88bc8d147dd75009f41803e8014e1d009922ee45d18efcf009b8ba49d6eb1db60093971d35f533cab0091ff0a3bafc89940085759991400489e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103773,0xa1431f34020d3cf009b9728401d1d991009f857ea978fe71b0099d9ededc50c4aa009d9a757895c1a5f0097bdcfc441d7196009b664f19b8146a80095333ea1af7c9de00978e8b9ad226d18008f119eee1f88681008b08c9bb4ec6acf007deef33f9c196c7⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105051,0x93aa41ff03c82550093bedec1b8dcb6a0093ca8a79c6541b2008f9a8b3d1a1e1070091019cf8eca4fe900911b61b99f129050085635892b9f12430089a1c11fd29d900008b1d26dab86179c009d6e55b55fd77b00097cb397a97e1c6f009bb17b6bb15d743009705097630e4b2e0099b7b52f53d43220093d27e3f2c3893d009764634e370923c00912ba93c53cfef900934c4416a6ec0a5008b4a3eac51c01960081cc43570a9ff9500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107013,0x8fb6d1ac79b4185008fc9c4a4a82834700000000000000000008ba8f5c341586ec008d08cb4f69e28b20000000000000000000810ba962ceb0cf70085aec67899d3d540099889152e9d33ef0093e84a38cdcfb390097c7474423c729000930f79b8d97bb5b0095c2fd88b79c4c4008fd65a4b180aea20093691d3a872b9c1008d2911aab435961008f687ac2d15e48f008754e4745c9e6c50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108294,0x8bc5c8e658cce4100000000000000000000000000000000000087dae3bb9fea6c20000000000000000000000000000000000007d14011cce375630095943ce90c487c4008ff445250e256d10093cf57aa967b3ad008f12c92a1d2a9f10091c582647a3787a008bd51e3e88bb1be008f68387d8ca6fcb00891e90764e7654b008b688650b3e066c0083017db0b3ad4a90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109306,0x9195b3c759c081c008bf4172c3cd30de008fcbcc7adc36372008b0f0b58bcbcb0d008db94ef45003ce70087c11c315c5043e008b4fa84ce1f19cf0083e7244579977120087266e2f6bd8a6b007949f4f4b6a3ac20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 14259385591920796161542357596222106941002410954586612779047058408

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
