import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,28⟩
def factors := Factors.ofNum 5432 10352 6137

private def p28 : Recipe := ⟨0,65537,0xd19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨575,65538,0xd7cf7c3826f91d200d7d0ec5eff1738700d7d1de29a0c741b00d901846d7f4066500d907439947d4aab00d90a89da18583b900d727730d22a07e800d7842a591d01c3800d7b67cb50d58b9900db32cfcb8ac101100d727e9a215456d300db899000b84500800d77a11f090608a300dbec6d7feff73ec00d7d282e4c04d60b00dd26662e5b6717900d90c9dc7000f05600dd399d9a2c0a1a500d7d548d1783bfe900dba0ff536ba788700cfb86cffe2c28ac00d7d142b431c233700d7d2b2db09e04ec00d7d3a4a5ab9057e00d9029c5f3adff7100d9085b8b03743b800d90ba1cbd3f7cc600d729ea442ec554200d786a190292699200d7b8f3ec197d8f400d9a7b9baa91f9fc00d728f30701c5ca200db100158c14b4fe00d77b720b11b849d00db54b424696d59200d7d44960cb1677000db97c9a8687b72100d90db5b8bbae96200dbb0146055760e300d7d7c0088460d4400db09949cce7265700cfdc7bc070c3d27⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨739,65538,0xd7b94638af1589300d7bc1749efa00f20000000000000000000d74ed8c98edd43d00d75b16131bd91cd0000000000000000000d32b5ac561795be00d3dd7d514ba6ea300dd05f0c8521cac400d7d9ad4c4b213e100dd0be8fc060a03a00d7df5a67e613e4400dd02f90267a296800d7be0416add0a9c00dbc46f4c896594000d762f54df8e1a6300db2d302b9855a2100d52fb8312e7ea4600d3ea549a353d05900cb98fa7d2174b9d0000000000000000000d7bd22cb19f91a100d7bff67cfd10e6b0000000000000000000d7524944d6669c600d75e91c720557490000000000000000000d3335f54e29663300d3e6444d96c246d00db6ebe1debeb80100d7dd4eafc6b169100db77e8e4db7e31d00d7e336dcd78aeb400db6c3602aec175800d7c1e513fe4034200db3f310bd5b403f00d7667820ed2168f00d9a8cbb70338c6300d534572e0245d2200d348e26ed32301e00cb627de1af93188⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨395,72224,0xd5e873f92d2c94f000000000000000000000000000000000000d51c0ad1aa14821000000000000000000000000000000000000cfa2081afff952c00dbb6caaf142d1b500d77a6a2650e198c00db818fed6ed97f500d7462950098c8f800db3674fabdc4f0200d5ec7d138ffe4ee00d9b0fdaf70f626700d528f409df357e700d7a8ed87840d2c900d151b95e32389d300cfe1e898759d8ff00c720ea46b80ac89000000000000000000000000000000000000d5ef35f0e5d8ed6000000000000000000000000000000000000d5202500728682d000000000000000000000000000000000000cfa40c2c5ae369000db3611acdce075100d77f289a47fc3e400db117563670f98900d74a6cf865f829100d9b9e2de793fbd300d5f3475a75a1faf00d935b8b321210a300d52d28a5664363a00d730e0aaa09e26900d153ea8c260a65700cf4ae4b29190f5200c71348bf586ad5f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨501,79610,0xd9545bed954107d00d59419df6e3ab1200d90e97d5e5fe3a500d5378079c45286500d7816041c8debf500d3954fe90b117d400d5cf7d5b377a67900d1915c0b6b0049200d36f753de242fb700cd2b56664a6299900cb13bff829cba2d00c1b9ef3fb506212⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨569,85434,0xd100622b96ed5a700d1078dff539026e00d10c43b75224e6100cd652b05fe216e100cd9dec3c45c422a00cdbe42c8409baa33ac53996a633eff9900c7e8b5e60bbc7cf00c951046e9fd2d4700d7978d8df4ae85e00d349e3a28818d2800d72a99928043a6400d1d40205a84708700d58006d7de9bdde00d10f792a0874f4700d393dc0bba5d30d00cdd2c80d19f5f2e00d105ac7eb11785200c989ba2d522da6000c746ebb68994df000bde9210d20a873e00d1011d815fc1f2500d10849551c64bec00d10cff0d1af97e000cd66aa6233f4b7200cd9f6b987b976bc00cdbfc224766ef343ac54450935bd8e1100c7ec25d01d0ca1100c952bc63a87ae6700d7235d90777a58000d34aa8750478a6d00d5ad60af4d2565800d1d523bbb92105a00d51576a8c6faf8500d110347fd1498c600d32685e829ad55300cdd447694fc93bf00cf8550a91d4e6fd00c98b72225ad5b7f00c5dde596b4a19f100bdee42a11249893⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨651,89660,0xcd3de51a9586b6a00cd468f3c957d1de0000000000000000000c9b714c159274ca00c9f99338a4376f00000000000000000000c1caadedef6c43800c526c7947019a6300d51ce59dc01f9e300cfc46bf5e601f1b00d38d5e7b328b8e300cf30b5d8217558900d1e44fc1c3d56d900cd4c952e52ce15400cfe8d0c64de0b0c00cb12ecc5793c4c000cd4495d8f32cfeb00c5bd6424e28e11800c378384c6c5734300bb11dde45eb59df0000000000000000000cd3fc08371ee0fe00cd486efa7711aa80000000000000000000c9ba6bf5c8fcb8500c9fd092906a9d260000000000000000000c1d8a2f4cb32e1300c52a309bdc7625100d398be24ccfa86f00cfc6a9b57ae69f900d31ec2b48102fd000cf32495ef6cb1bd00d15f07769d87e9500cd4e77dfc5ce49600cf64fdc5ce59d2b00cb14b17e064bfbf00cbdfd7396d30d0c00c5c1201be4107ff00c315e740434bb7e00bb13f93c594da10⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨692,92018,0xc982244f845a1a8000000000000000000000000000000000000c714e4013586abd000000000000000000000000000000000000bf6b36721f8cd9100d169812d00d976900cd1c03ec2642ca600cfeb7750b7e9a1c00cb74a2d9e21e41100cf237cf4a83ada000c98a9798f4590ab00cd1eaae75c196b000c737edd51a9710400c96fba38f1b149a00c1966faf544b65400bf9e7bb49a304b100b5f2069d04a3042000000000000000000000000000000000000c985997719afd45000000000000000000000000000000000000c717e805d0830dd000000000000000000000000000000000000bf75da2b8ac827a00d103cdaf377886600cd1e3cd8268b42500cf635563edba57300cb77ad42047c8a700cda73822a9f132800c98e15f68822f1300cba32efc972fecb00c73b12a302400cb00c90fdc9f165dbae00c19c531c89eacb100bf33bcc14b5a2af00b5f8b7dfb7f0bf6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨754,93586,0xcd38bfd3f74c42100c956d44d82c1c3b00cba3dd0edbfcad400c7b89af493ffc9b00c9e6ca222da9b2000c5c25cc3b24cb8200c7cc8b700f96f3100c345f0d6e24f3d100c50c969c67fce9100bd1d46d71d5ff1100bb208999b8934ac00b160fc171cc835e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨564,95473,0xc1b7b9922d140d500c1c7a953d2f970d00c1d220cb766728900bddd4826cd42db700bf1cbb21071a45500bf36fe118e038923ab562d9703b6211600b7e66b7d4b8072200b94b84f55e4f8e400c9f7bdeb63ca31300c585c24ff0a025100c947d07923f85f100c3e6400c6665d1000c76b8da512f53fb00c1d9424c44eecde00c53f09a2b8ffc8b00bf47a834772989400c13a44b6898e74400b98190c2ed9fb1500b7506fc1d95b92000adcb2e4893c7ba000c1bf1908892985900c1cf08ca2f0ee8f00c1d98041d27ca0b00bde98982702e8ee00bf22dbced8901f000bf3d1ebf5f7962d3ab59cd97fcd5187c00b7f8f857e7a051000b954cb62ac5f7db00cd3a9f9a589f74900c58aea2af7d77ea00cb997ce1d27698a00c3ecebaa1b720b700c9c621875b966a000c1e0a1c2a10446200c78e86414ba742d00bf4dc8e2489f63000c38891252403fa100b98ad7303bafa0c00b9a44219dd4aea800adeac5cfc0ad4d8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨849,97140,0xbdcd7d8ccc86c3c00bdddbd182a0bd410000000000000000000bb02a492368649500bb34853516b79cf0000000000000000000b300952344ea55000b52ccedc1b10a1300c70fbcaf1b8379300c1a1734754df5c900c55bafa017713ec00bfffaafb329ca5700c37b88b6832729400bde9134a0f84f8d00c14e65a91a7d03900bb55dc25056c60d00bd6dda2a5ee0fee00b5be4af2d4b5ab700b382c6f0ad377c200ab0c8cb60dc6da10000000000000000000bdde37841f5a21800bdeea2b53aa812d0000000000000000000bb10afdaffd64d300bb430e40e1cb954000000000000000003ab356f13e044fec800b5494658226e3c400c95370699c1652c00c1ad4d61fd774fb00c7b24f79b2486dc00c1078f90172a0ab00c5da17de3c0443400bdfa16a3b87c8d000c3a1b5ed241e78f00bb64b4fe9c82faf00bfc900ad3d547d200b5dc8208a83a96100b5e3241153df77000ab489e7bf3fd0f7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨974,97767,0xb9f154d4794371d000000000000000000000000000000000000b733a0e8933dadc000000000000000000000000000000000000af90c1122c539ba00c31d7378e2b931100bdb5519b5dbb31800c16b7ae8b5894d100bd0b013c105fa7000bf8c8dc47e4f73400b9ff0e7c6158eca00bd610428b9ba73000b7649895822724800b991095b522acb400b1a33531657018100afac214ece1de0500a5fa2c9e878b280000000000000000000000000000000000000bb078f3dced3f8d000000000000000000000000000000000000b74dd3a0d49230b000000000000000000000000000000000000b10c1ab0d30cb8f00c56491e5d8f5e4f00bdc9ce9d23cfdb400c3c60a200003ea700bd1883a89877d1600c1ef5a769ae7ae900bb0e9678374ea9e00bfb8f7f9ff406f000b77fdc7f8c58e1700bbf4f3f81abb84b00b1de7967d7624d600b30b65fd9c3420e00a74dee4ff45c352⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1196,97924,0xc17455f77b6b2f300b9e85fa9517405100bfd9403dc83dea000b92b6a69d713f8200bf01238d0c3b3d500b7202f4b7bda62500bbc334d71bf31ca00b3898c6fda5fc5700b7e64bfd207117500ad9b1ae463c00a600adf5158739bc73400a3211b6b20e1dc7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨696,120742,0xb51f405e7d4e4e400b52b24d864e755000b532f45ec398fef00affd75f69b155d300b12faad4288990100b14b8d066d1220d3aa75606866142eca00a9cb2797b0f848d00ab39f64333594a200bf6f11643328fc500b9a3804beb419c300bd7a28f0033f39600b79c9f1ed17f43d00bb490f73437887d00b53846a211b5ce600b7cb31b71e7374400b15d3eab25dc8ec00b37f007e6f54cb600ab6d9b26d0d20c900a9654991d50f1d1009f59148e5b1416a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,117469,0xb12076cd763250d00b12ba4c25e63d730000000000000000000ad1379dc82feba800ad488adf5ee1ced0000000000000000000a3cdd348dabf1f700a712e8dc6b953d900bb52afc2201d37d00b58161781d73d0000b9669c2d64c373400b3864e0c47f4a7500b7434e8bea7e84300b1337593ff6be6e00b3dcec00d6a74f200ad6c028fb12b79100afc150c91adac3500a79d656e16afadf00a57e33db93117cc009b7bc5f6e7d83e2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,115456,0xad3201bf9c0912c000000000000000000000000000000000000a94502e42588ea0000000000000000000000000000000000000a15987f286ae80c00b749a123c9518c200b1775396922a0e200b563b4939282db900af84576d4dbc40800b34908ff613f19100ad3afe16a427f6700aff45f16680596f00a9791fe8e2e3b8600abe8d05c874c56700a3766fff726f2ea00a19bc9c8e7ba98f00975834e9ce98121⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,114484,0xb34f8fc2aef7b3b00ad7c9df9b820f9100b16ce34e11ceece00ab8ccca760c3bef00af5337c2db6b22b00a9422ba53116eac00abfdb7ba413c26e00a56c4a6406c66aa00a7d2e83c22da340009f009251ce2b7ad009d7be78637ebb450091e01b67b8c264f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,115141,0xa526441a6490c1700a531aa974f72c3c00a539275ed73d9e500a10407b54bc96ff00a1378b06312699000a154e4fa1841c6c3a972c2a434df0a640099aeceeb7581c7a009b26d3e312abfba00af5b8ff5297225400a986145a48afceb00ad764c540d014b600a79164c67e246d200ab54a98ebb9d4b300a53e41426b5488500a7e8e6391a6ba8000a167850fd91987200a38a2fb320bc0f7009b576f806a43788009942530fc042c89008f3efa680e9c255⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,116092,0xa12aa60102cfc0300a135cd6c79d3f0d00000000000000000009d1350bc12ea214009d4a866e39dce1f000000000000000000093b846943d25b760097060f9b228dcf300ab6145574c39ca600a5884a3f9b26b6200a979c3629ea9c3200a39121bad6b764c00a7570db741ebdcf00a13d97add8f4bd700a3f6044cc74af30009d6f7276ad89d21009fc593ca198ab01009788473ededc6e100957df407be76a4e008b6eaf6b3bcf897⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,116283,0x9d3acaf5fa140ca0000000000000000000000000000000000009941ef4f4a1e6f6000000000000000000000000000000000000915076bdcf573e300a766e759b58e16f00a18bed500f76f0500a57fe19aa867dad009f95a1d6fb8524200a35ea76880e14fd009d43edc7b8e068700a104bd42da6dd5a0099779429d178a8c009beb705f6aec56e009368784f84570660091a203b017af7de008752171e32d5ae0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116352,0xa370ed5f779e6dc009d943c12e0b990e00a18a49009415cf4009b9dcdf50de72a8009f67436af34c50c009948931f05adb62009d076935d37f5de009568a0494913b0e0097d67edece5f068008df7b08b9dc3000008d765e1d82553bc0081d358652c41643⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117078,0x952dee5e7d317ca0095390ff4dba8dbe0095407da0b9d3cd000910cd438518aedf00913e039f50724c2009159d1cd60da56c008755ab5cf42200f0089cd0a56c867fcf008b2f3820f054421009f7927262786d6300999c2c4ca731ab3009d8f442d64b21a50097a0a8cd7badf11009b654d864540ef300954568f96339de10097f84584b18ac1b00916b4b3b75eb7970093955c00166a5de008b5d540b4294f0400893b9319e487892007f441ab6b023993⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117477,0x912c2db2187195c0091373da69795a1100000000000000000008d13dba2c4047e6008d49e05c8b5f3cb0000000000000000000835d90b1efd9b0d0085fc471f8ed9f79009b721f85f01988a0095934335799711f009986a596395485b009396ea8f644b2f300975e89d4dd903b700913edd1196d87b80093fb1c5545f076d008d6d66041f7d6ab008fc5b69ea84e2e700877c5fc34fbcb2d0083c8389f16d23ce007511fbcb62e6f9f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117223,0x8d2f12c93bbcde3000000000000000000000000000000000000892d1cbcf31b3c60000000000000000000000000000000000007f686a5131b6e4e009765f50b51d45be009185e0fc26d0fab00957b01374ea23ec008f8b3cc2e8b1bac0093567fc9ea5ed86008d37f7637b634e2008ff5fb781768d42008961bb919ef77d3008bc98ba662ff05f00832bb88a8bfd3de0079d13d54d5638bb006bab443d628017c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117147,0x935b7dfe70b2250008d7a92f5920a70a00916f9a37d123023008b7efdd2af643d2008f49f558f7e3d6e008929fb8a9535dc4008bd6112d6e9a6bb00853412a63cd83200087808fc7276f7b0007ba3da646198326006fbe5cf33f420e300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118478,0x83d6fd41309de920083f28b473fbcdd000850112a50b1108e007f407f3acf937e9007fa9762c51c520e007fdd233e0bf7bca00730364dd972319200773d332ce7849740077b23cfb79edc80008f4bfdcd41a35e6008967eca399f0b53008d5926f947a2985008763d046fa75db2008b29d3858edf190008506635d1fa6d49008785766d255691b007ffdc8bb2353b0f0081e0e48bc3d765a0077f76e35dfd58ef0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120603,0x7f988896a313081007faf490413f19f200000000000000000007b06b3018b09d2d007b67fcc9dac48bc00000000000000000006d86c5eb89e9111007347162d772eab3008b2d8545e0580580085445ddbc67c8140089335d1b390680300833998e75babe3d008702a9bba74589a007fbe59c4dcfba6900834d1245517d7be007ba3e552c048396007dc3068e597013b0075038f9797711380000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122210,0x7b65d9959c1116300000000000000000000000000000000000075f9fff93509ca00000000000000000000000000000000000006992f3fa56534740087073ee53b613e00081198c2773ff1b6008508bbecef2b3c7007f0c43fdb10eeca0081b6f1a59ef440f007b7627d7a1aeb9b007f18936a34e387b00775159aeb224ba10079946827b20d993006f870649789d6860000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123425,0x81bf4f00916c0b4007bdc513a32f3ac3007fbcd941bb7287c0079c00ed0da5cd30007d6aa0b0d2f9cc400773042e0d04e4590079c1a31b542c2070071e1e83213e17420075341cf55ff97630065e1b89a758c0490000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 33700504586579246993465507155042019723748804950971238559396878

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
