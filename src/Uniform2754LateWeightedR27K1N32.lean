import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,27⟩
def factors := Factors.ofNum 5351 10066 6042

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53c237305be85d00d53c237305be85d00d53c237305be85d00d73c237305be85d00d73c237305be85d00d73c237305be85d00d93c237305be85d00d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨580,65538,0xd5bff5bba76928900d5c0b41f1bd54230000000000000000000d720fb3584f94ed00d7238f4189f007f0000000000000000000d73c4d9d2f5154000d7501d72ac1797000d9051397112ddb300d3fb8d4d249050500d95c77fc7b4407000d552dad825f83ef00d9d06a0b35c5d8800d5c135d4f90b65500db34439992dd30c00d72532191f8ddc000db8fe30132c916300d75c3d73d83127200db9d13a5f52bb7f00cfc5d34b5df86460000000000000000000d9111634694436100d9118b2cf3a34020000000000000000000d960264773c87ff00d963515178a1e9d0000000000000000000d9809c7bdba68ed00d998f48c9ec7ec900d75dfe71b3be07900d735990e2d28b5400d7d31c44aac41d900d79d49040bf65a600d937208afdc4d8c00d911daddf773aaf00d99c750fbd6237f00d96553f97f69a8c00db09ab1802ced1500d9a7daa00f8815c00d9fe9ad345f0f4800d1d4782d18eafa4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨734,65538,0xd715b1c99f6c28d000000000000000000000000000000000000d5e3b3b99e6925c000000000000000000000000000000000000d38e91c9daa481a00db187353cb45ad200d701a3f4dddc27300db2f80f12dc1c4000d714d67cbdd6e4400db3a7421ee0ebc200d7169d15346753c00db2b3fc7233d6a100d5ebfa72d6f774600d9bca2e6186084500d3e08c78f89168500d3e2ff709174e3900cb9938dab44c830000000000000000000000000000000000000d9528c624c807b6000000000000000000000000000000000000d92697ac7356e94000000000000000000000000000000000000d5e1d7cfb8ef76a00d97c8f7e726a40a00d93a50e0cfb20fa00d99c73b0e3eb38100d951a69a817ccda00d9ac145c8c3142f00d953ad815bc05b600d9988831d467dcb00d92bad5fef1e17700d92f367c412fd1b00d72349b3c3126f800d337afa0de9ec9a00cde32c862224f60⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨520,69741,0xd97c02b09c6117800d927c9503548c6800d95bd9a9267cbef00d909391408d80a000d925b323a69880400d7a4f878d77d23b00d7b17fd91c2321600d70dcc4c3e98a0a00d5c90b8b039c5c300d354f433d8c34f500cf20c2a71bbfb1300c9332e17dd54250⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨388,77789,0xd55ef6563d44a4300d56669166ad9cdd00d56b4d630b08e7000d339de99555a17500d3600549162594b00d375c235d21f7b43ecb4c0a1ae76b35300cf122f63c447d4900cf7bbad52a5283700db996809324fb5400d75774743d3cfdd00db4beaa815f9c9d00d70fb3ae4cae51100d9e4dad364bb16200d56ea291ed3aba200d92ca387c9e010d00d3838d830ddd3e600d5fca6821fc54a300cfbc52f4e68729e00cd8b17f1aa38b8000c527b00f161bee600d55fdac919ddfe900d5674d89477328300d56c31d5e7a241500d33af7bbb2ad90100d3611e6b73790d700d376db582f72f403ecb58075a074312900cf13fb7dadb888a00cf7d86ef13c337900db1abfbbc48a8e400d758316e83cb20b00d9cc893c642141b00d7104e67681eff700d951ae4a2f7e51e00d56f8704c9d414700d7a57990276d5c600d384a6a56b30b7100d567cda2d92f8be00cfbe1f0ecff7de100cd0b76f0c7e206e00c52af06af63bac8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨619,83489,0xd3055c1cb67a03200d30ad6a8bc79a650000000000000000000cfb486e5d95dc2500cfe723c1fee49b90000000000000000000c7eed1ebdbef31c00cb48e4f2ac64bbb00d96f9ff870b71d500d52c3ea1b4a5e7900d91518bfef91f3200d3b828076731f1700d774ff01c9f2e0800d30ea22be7c78c800d5aa0c0acb14b1200d10453d36ad856000d34e1bce297a76f00cbf3aa0fa6ab4a000c9b091cba2b3c7a00c147fec449f80f50000000000000000000d306bdab8b7f23100d30c3adbc6366490000000000000000000cfb767ddd2f21f600cfea1b43de85aa70000000000000000000c7fd28d5da46a3e00cb4c5069cd9c50200d7fe4b24f8edf6900d52d9e515df164200d7828c24eceeac400d3ba40ff45d9a3600d7051b096d0dc6500d310082ba35391f00d52c0332354443700d105d6bb0a1e53000d1d9f1fba8c523600cbf76c427b2d74e00c9338c4b5e2f1b300c1494c69092c626⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨659,87135,0xcf65a269800404e000000000000000000000000000000000000cd21efaad7d6a35000000000000000000000000000000000000c58eb3660bd0ce400d718922ac2bdb5b00d1c2aab5c62456200d5947d4234b817c00d13b12d3e3e1e8f00d5021720482248700cf6bedb1583b54c00d31445bc50e683900cd3f356a524d5a200cf86cdf2f846da900c7c62e22ccff6d200c5e005c3a2762ac00bd27adec3fe2502000000000000000000000000000000000000cf68895f186ee4d000000000000000000000000000000000000cd24b107735aa16000000000000000000000000000000000000c59905a3a643c8600d586a0723f1956f00d1c5eb9853a1b2100d51b1447ce1eca600d13d6fa4c37894000d36a9b871bb07c900cf6edb458b35eb200d186aaa66af6dcf00cd42119d278c35f00cf16bcb6bd5754b00c7cbd4925fdf32d00c55919f18f98dff00bd2a6dc40e3197d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨722,90009,0xd30c96c1210510200cf3439a14461b2800d177970eff3f0c800cd9e0f6c47020f800cfc9b3fbe5a8c2b00cbc0dae93fa9f3c00cdc96880f45f9bd00c95c8ae08a8e6af00cb19519b47f1a0b00c33b24689df394900c1459ecf22c616700b7a0bae130711cd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨601,93018,0xc7ccd0876ce289c00c7dcb2a1b18895f00c7e72121aa9682100c502b55526be9a100c533fe914a8847000c55013b2245f4613ebb89549e255d98500bf0f7cd408f035400bf710ac826d83d900cfe6dadbccef3f200cb7ccb22ef63f7600cf459446778e65c00c9e932cc620bbe600cd74ffbb60e698500c7ee3c86739a14b00cb528ca655e5fa500c561e5a8ae691d900c7570dc969646c400bfacbf0c9dcadd900bd7c01d47230d4200b50cd0dae003d9b00c7d0c11a5f0557400c7e0a334a3ab63800c7eb11b49cb94fb00c50617bcb032b6b00c53760f8d3fc63a00c5537619add362b3ebba91a968432bcf00bf14be0b1e251c100bf764bff3c0d24700cfdf0733f2ea62700cb7f653f7a407d900cf42848351bfc0200c9eca7c0cc4a99500cd73a4b6713ec8800c7f22d1965bce2500cb556ef11c077b300c565481037dd3a400c7658220bcc89c700bfb20043b2ffc4600bd862fcdd10806e00b513d7eafb0fd3d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨564,95569,0xc3ef6664f2ad5c100c5000eca4c0ee6f0000000000000000000c11c4de570c74f400c151ec2d70fcc590000000000000000000b92acd86ee29ca100bb52f830655a51400cd15af74c8215d100c7ad857cf257bda00cb694fbfa675e9900c70bfb18195ca3300c9922cd53f74abc00c505e28765bdb8b00c76957214a428fe00c175c0c9814002100c3939867a73469200bbf4373f4dc734b00b9d76b274a9fd5300b13c707be255f0a0000000000000000000c50117c8b1cc28100c5097f09e31d1060000000000000000000c12c12f038a1dfd00c161f6adff4bb42000000000000000003eb980263c9e77e5a00bb7112df881503a00cfe00d22533a2d800c7bab7627a766f700cf384f76e09a9bd00c7148ecc83ee76100cd5ba1d0b3c191100c50f5ab8e6559b500cb3855d83e7858e00c185f75dbcd9dac00c75cdc14587f45a00bd09a7c21d6fb1900bd977c170e78f8000b16cad00916706d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1259,96789,0xc10f4593e9d10db000000000000000000000000000000000000bd55e687d03fa0a000000000000000000000000000000000000b5d3ea38a94796400c92df654efcfb4400c3d094ca7b1434400c7848855bda51fa00c31ed2f1ee8cb3900c5ad29ef040ecc400c1167e8d4a8601200c3831dd2f2d7e5900bd8adbf2fa7f6f200bfbf0fc2522d08400b7dc0196371bbc200b5f8aedad924c7b00ad2ef2884f32ec4000000000000000000000000000000000000c1230903e787f6c000000000000000000000000000000000000bd791eb523c3dcb000000000000000000000000000000000000b7408b131293c4c00cd0502949ae9c1000c3ebab596c5cd9900cb4fd6f85cd4e2d00c330a5287dcc50100c972f5e721b9eaa00c12a6c817c39f4100c74e9d9f7ef8add00bdaf135f64f2d2d00c3826e572f97fcb00b9163a3bbaded7700b9b43ce41b01d2a00ada9b40c1cdacf5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1433,97275,0xc916ddd2cb8331600c10ea00fd668fb100c764f613b75a9ff00bf4ec58f09978da00c5875e7a81c867400bd46ceb27d3eaf700c35b07ef96bd7af00b9c8fac1b71e8d300bf7c02151cfc0e200b3fdc36428e0afe00b59f05fcfa7be6600a9870a31cbca910⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨838,118653,0xbb404f6e8cdbdeb00bb4d33c6524832400bb55ab587197e2600b728822823ffe4800b75fa698f41702e00b77f11f3e9a4c0c3eadc6a2a80b8941b00b11e2f3c7d6afcd00b185427e1d1b24000c57f0776acb31fe00bfbd344142ff8c600c39205272faa6dd00bdbec66769618c900c165fd22e5cf59a00bb5b7018d16b70e00bf013075bbee1bc00b79301fa46b4a2c00b9c200a1aa718f100b1c457b68f4c3ae00afdd7536cd88ec800a5d26c115cd3d47⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,115745,0xb74a9720323f61d00b756ea6680c39430000000000000000000b349781a015eba600b3860642e995df60000000000000000000ab2e339e9672d4000ad597af16af45aa00c16e86de69d219600bba632a94b6accc00bf8a5df4cc8df0d00b9b32e7bcd7d20d00bd6aff1aa6350f600b75f875705515af00bb12f05ccccef6b00b3ae78b93e0eec500b70dccf4e8b5e5e00af01dcec37637bb00abf6fb9fb0800c900a1fc5a1b3b7ff3c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨313,113903,0xb36756bb8f64bcf000000000000000000000000000000000000af8be6c4a496cd8000000000000000000000000000000000000a7c43dc7e66deee00bd6f710e8019dc900b7a74e02c247bbb00bb9268390d05fe300b5bd1f7210870cb00b97b5cb4b7316c500b371717f2e37a9000b72757f611d9fb800afc8236239a850300b32a291965ac9f400a9d9eb15741cb6f00a90ffc8305a7ffa009dd26239754630c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨341,113069,0xb9805384cb3f4b700b3b8d97a32e469e00b7a7953ce0bb0d900b1d26152ec3157a00b59089ea22c570b00af828c51d6ab63a00b33349882651e3900abc21f6f38d84f100af21a9f083e49a400a551257403ed62300a3fdd6587924078009955aedccdfe05d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,113838,0xab6912485b783e100ab76bff4ea820f800ab7fbbc18dae01f00a748b7cb7561e3600a7885e3c5673cdd00a7aca295f96ce1e3e9d98c5d1b52c91b00a11de1607c0ad6700a1863f144cae79e00b597c69d55bbf8500afcea343e73db3e00b3bc999dbf34b4900ade282fd9f1ca6a00b19b114420fc27800ab85da980e958e400af2cff0ab24268d00a7c3a619fcf4d1500a9f5f4145c5150900a1c61e89183c0b3009fbf0adfd21796f0095c3669706bb920⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,114873,0xa7757fc22711d7700a7831124cfd40660000000000000000000a3633d5d6a4e6e700a3a80d78a71348700000000000000000009b2f159b866a16f009d5f4333b8afc9400b1a7894b446833600abdb41cfbfb71b100afca1f893f0613a00a9ec147edee5e0d00ada62a4f3d09f7600a78c8a2e8b251d900ab3ac2c18fc863300a3d60d3058b749b00a7250b0cd5e078b009f05742183638bf009d0acb6231e6b0c0093054435db02219⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨275,115121,0xa390bcc216402670000000000000000000000000000000000009fa59cba2ea487a00000000000000000000000000000000000097d2b9b5c5ae9c700adb70d2eeabde7100a7e94999389533400abdac543f718ea400a5fb49d02309b9600a9b7c3fe07dd0ac00a39c02f37ac554500a74cd3be0a2ef58009fe916ac13cefa400a341cf320c62d700099e745007ff4de000992720c3f6fca5a008de89e555311e83⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115236,0xa9cc0cc56fad82200a3fd1c5751583ad00a7f0d9102d75b3a00a30790702f628d700a5cac1cfb0cbd02009fa95aff1fd87d800a356060b8e0ad49009bde34701b97cd7009f38d57afcd547100955fb60d411ae6b00950c19ee6931bda00895d6cf2ff0b0d1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115994,0x9b8e2088c9f508d009b9c8975b2e8d58009ba627435d0f07e00976b7c0de54ae2d0097acb4c37d34e880097d193c22aa65b1008dea3c96ed85b750091453372f71bd560091aaba61c16fcb200a5dee26b3b68c0e00a108408b1991e4700a50010f54a3e8b7009f0e1a27a867bc200a1d04aa0c6b6b6a009bac858be37c2ca009f4d3dde5e884b40097e8bfb5323bdd8009b139eae2fbfffa0091eb1f02f2bd8fb008fcfb669df08f120085e70100b3a8105⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116420,0x9791ca1956981270097a045c6d582c0b0000000000000000000937b12f796bcfdd0093c33d35874ec37000000000000000000089fd430ba241fb3008d691e6cb577e5b00a1dd9a2ab32e09e009d06b72683ab044009ffd0dd33395f65009b0bf135c8c33f4009dce83c7820fccb0097aa3f838500f04009b53fbd0bc663d00093f2adbaf2e49390097381459050c40b008f0d00713187c48008b559c7b8d954cd007bbb0f75910d033⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116195,0x939ac62819903db0000000000000000000000000000000000008fa1dd2b74c57000000000000000000000000000000000000008707a36ccbc9cba009dd487150e2a2df0099019d0f9fe6d8c009bf4d3d6ada150b009707dec7b542cfe0099ca07e871706a00093a68c1019fb877009754bd3419a5273008fe8aab0c6422b600933d42773ddf9790089aa98e3ab0e21000817390e3cc4d76c00736c0282fd9dac7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116162,0x99ccf7ea62bc9970093faf54b1fe469f0097ec12304df3637009302f28a363b8920095be99f41bad0f5008f9849ce2cc0d730093427246ce4dc1d008bae3625d094455008f0c7d56f7b79720083333b564d4e4bd0077797b215f4ed6200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117549,0x8b462097c427aef008b5901376a60a7a008b63b176b1511e50085c36473fa88d7200872afc5470dfe2a00874f1143dd314ca00797ba0e03afd4f2007dd03a811a5fb72007f3dc21c2e54e6b0095bdab8fdcb3f13008fe7a16d88e87140093d339d40675371008de66a0b9d96733009197474995dc154008b6af9e30fd3244008f0d9b836ee0f9e008765dcb73e1e79200895343ad91f24f2007f7063f20bc94780000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119739,0x871d02f3bc5839500872cb04d910adc300000000000000000008175ae7015cd7ed0081fddc62762b2980000000000000000000751df3c4cc466b90079deb2ad7b8f4de009198cae2db842fc008bbbb4803b69c01008fa3e2d86e9cc760089b077ebcf0c76e008d6497f9ebf13b200873712430d3493f0089d0557bcd045f7008328dc8741d2fdc008540569044f7f5c007b7bdf6837e7af60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121390,0x81f6c857eccade50000000000000000000000000000000000007d6a9d84cae12790000000000000000000000000000000000007126dd7079b0667008d67e04f597fd0900878444ef927b144008b6c80731c5b24a008574cbd90f173ab008930d2ae503b267008306b071580079b008589fd68b68ccea007de1000fa1d5139008120dd7f5e5589a00771e22deb171d4b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122618,0x893414334d5a55600834ae926fed4c45008734882653f66d9008139a1435e7b55c0083fb5a6b96adbce007dae6bf0283d77200813df70ea307adf00795ac8aeebbab06007bb9ddd065ab4e1006d60811c1bac1ed0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 446227096308404579156299135099507688897482582461657043182475438

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
