import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,28⟩
def factors := Factors.ofNum 4280 5233 4452

private def p28 : Recipe := ⟨0,65537,0xcf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨45,65538,0xd71598922bf6a0000d71652ac88be07900d716cce6acd361a00d753f7f9a8e150400d759c758eae9f5600d75d16d4e80f9dc00d72bb4c4b45b32200d75a931b8e98e1000d774033846e0ee600d951f232262f6c200d547895bc8f346a00d9bd025f16d35c400d5aee0281d05a2700db227f9bc665d1900d717202c7045d8600db7588aa642d23500d75f309d65b6f5500dbcb9d61a01ae4300d78394afcac275000dbb53492743f76500d1856d4b91244e600d712a3532d4032e00d7135d6d8a079a800d713d7a7ae1cf4800d75017f22a5ea5d00d755e7516c674ae00d75936cd698cf3600d726bb2ad0fb4e600d7559981ab38fd600d76f099e63810ac00d5d753a4b9a80dc00d54433ecef3852400d73664115bf5b3c00d5aa6a9ebd9d60300d79540191fa33ff00d7142aed718f6b400d9045ac65a0592700d75b5095e7344af00d93e45f3dac929700d77e9b15e76291500d91a4e6afcadfb600d1540804f8539ec⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨70,65538,0xd74ee5818b1890600d75092188771cba0000000000000000000d71b1d5126b3de600d722e5b6896f0090000000000000000000d3860245460125300d5072f3a3c3cb8800db5f22e3750f75f00d74127984c00bd500db76dbd62bf202300d7544a7179af3e200db7f29b25260aff00d751b6decf6b35600db692efad1e6d8f00d727e3a4c540cbd00db106a1b70f39cf00d53633829bd6f1600d5eca490c0a056d00cf2ffbfafba769d0000000000000000000d7462152453921e00d747c9888918ad10000000000000000000d711508a098660800d719050d68c62530000000000000000000d35b2f3d52c346800d3e2032213d1ea900d7efd6f29450dd700d73a2511fb48b3600d9091458548b1e200d74c69fc0344d6f00d90f6c1bf13c18700d748eb5346f91fc00d900862111ff63c00d71df65db3ecc9700d78277d4b0a251100d51f8dce80b046000d34e6f7383e6c4a00cd3efada2e3ed88⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨53,70045,0xd5bda4c04620756000000000000000000000000000000000000d5238d904a3f4ab000000000000000000000000000000000000d163e1d184d7c9d00db6259ede1492ff00d7353579511fdae00db4406734c20c6a00d7164ef8743384200db136b47e9de11500d5c09d3ce9200b300d9a01e017c96f0700d52d8c5cef95da300d7ddf850bf001a700d1d59171e39d20600d360dda9dd1a61800cb135ac92d8f2fb000000000000000000000000000000000000d5a26043c0c7831000000000000000000000000000000000000d508c9459340df4000000000000000000000000000000000000d10c800b4bedad300d7f921a65f4b86000d7281d0914dc87100d7cf52d5528890400d708cc2c2d0cff600d78af144a68d4bd00d5a546341e5eaff00d72b839ff8b9d8c00d512811e6b29c0400d5581d0370d846700d179490caabda3a00cfe3057effad91d00c93adc647fc8e6b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨184,77495,0xd742f0835a3c74a00d55e5acf9686cb500d70c1bf115c333900d51760768e258df00d596cfb9d05230c00d37f4d97db420bf00d50e2db0c9d93df00d19fd1bc85d14ee00d305a8fa4df06e800cda2975ba373cc400cbf4a9df9664c2000c53d45db6173c80⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨364,83068,0xd1156ded754d08e00d11c3611083e56500d120aa501d169e700cdbe518b7fd8dae00cdf91e32fd40ed500cf0d4f7f83e609300c7275bc9fab98f100c9826c0826e7a7000cb01fffc260afb800d78825b49f2210a00d340c4d4b8c3f9200d728f630876431500d1d85abee184fc800d590ff0c9253a3500d123b327ba5db3d00d3c79acb8d9daeb00cf17f0c31472c1b00d15c60b410a330600cb29a6bc6d479be00c99ead24709efd200c148700d80cf1e100d113b1834211f6800d11a79a6d50344000d11eede5e9db8c300cdba8080622501900cdf54d27df8d14200cf0b66f9f50c1c900c71c8d7e37d18d400c97d04e24573a6100c9fe98d26aa1f6200d51adfe68db449200d33f08705d2d62900d3ae93502dafb2200d1d5c2221b67f6600d323e5d9feb9eb700d121f6bd8722a1800d14e0e9664bff5100cf16083d8598d5000cf026d7f30e699400cb26f3297c8d9b600c72261c2de2448700c13cf8e680f1e4a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨421,86905,0xcd88a149367993d00cd91a1fafa429da0000000000000000000cb39fe6044c78a200cb5f7f0afe324ad0000000000000000000c3f25e34e95192500c703846805885af00d5349c83390e51800cff0154c14c7bdf00d3beb3c5bde961400cf5c77eebceefcc00d31f69c56b6f9db00cd97e13a9efd5b400d13a3e71844671400cb785f1c703a2fd00cddee11aa7a76cf00c7710a00670d8df00c5e3e87b4a8df2f00bd946b733c6f7040000000000000000000cd830c25019a14200cd8c028fd7f4a5d0000000000000000000cb33a87e9987fcb00cb5901ff143634f0000000000000000000c3cb6f5bf4522ab00c5f1e75b1869e6400d1bea32b8f01b3a00cfea5efdd33768000d144ee9f65ed7f500cf583b1c8ee267f00cfa3a17028dcee600cd923acf0dc516400cdcd8c08bd3432d00cb71c9363a9222500cb624895273bc4800c765f6e7bf4553a00c3643817cdba48b00bd5807a63907adb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,89090,0xcb0d515cb4c913a000000000000000000000000000000000000c7b7108b3599196000000000000000000000000000000000000c1ae61f1e67aec400d1bb17a7fa24a6e00cd60b61145ea84600d139007a6ad47b700cbe33c777ca178500cf88099e6d2051600cb1232e9365260900cd9fb7f475e263b00c7e1f6a53e6daf000cb2d269e966fae900c386e935cca9e6200c3270d487c3459200b9a943bfdfc23e8000000000000000000000000000000000000cb0682acdfabbda000000000000000000000000000000000000c7a7704987babfc000000000000000000000000000000000000c17f9fa4cd64b2700cf412d9d8b7671400cd59d6d6ad16a6a00cdc82be83ebe7e900cbd8fb40ff2c52b00cd1eade73513cf800cb0b56ecc84d19300cb31cfe291ded0700c7d1e7c28dba4d000c7be7117c847dd500c36cc20209311a200bfa9892eb4567b400b959ad1a953cc29⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨449,90771,0xcbb4bc2ace8588100c9cd205a5917e4200cb30289771d118600c933d923c9f245c00c973b02f108739900c74e2c10b940dec00c77adc70fecd3e200c50ae34e9e82e3000c3f7c0782c053f700bf33864c438588400bbe40ee8d659d3c00b51dc7c821c19e5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92803,0xc36dc9fde03f98600c3799d3353af6fe00c3816162781dc7a00bfc25f8807d5c2500c106ed1b1c6911100c11c6e0178e10d476b7e7fc511a1a03800bb2081e28cb602400bb7fb42afe9fb4700cb74b4932602f3b00c723ae40f32746000c9f52e4444b2b5c00c5799dd9504db4200c923601768b1de200c386abebd32754700c712424e6086a8c00c12a1337c196d3300c338abc7975005800bbb9f6fbe4d7f5400bb043e562d874bb00b1a43ac6925a10500c374e4772c2a01f00c380b7ac9f99d9700c3887bdbc40831200bfcef3a982bf70d00c10d372bd9dde8600c122b8123655e4776b917fc4091b8f2500bb2c3f82ee8d83d00bb8b71cb607735f00cd84e6ec0b09d4600c7286c00ce388c400cd057af37e177d000c57fd8a0539266400cb3009a46d1e98e00c38dc6651f11bde00c91e2d70087882d00c1305d487f0baa700c546423ea3c35fb00bbc5b49c46af76b00bd0f8d8bac41ccc00b1c5235e78d6c31⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94427,0xbfac49544435d6d00bfb941a3b9a387e0000000000000000000bd151ec48fe01c700bd405941bf885ab0000000000000000000b594a2b159c11ae00b78c60583ffc36d00c7be6ae386484e000c35ae0787fcb02000c7273c637242e5b00c1b9a1342b098e400c5528db950e1bd400bfc24a714ae9eb300c340e1df73f96c500bd5d29ba7393a1b00bf922dac7645a6100b91715d1e3e1ed900b7607ce0ffb08ff00af0c08949424fb60000000000000000000bfbe6d745356fba00bfcb8fd11d64afb0000000000000000000bd25ec74d8c206400bd51a80670925490000000000000000000b5ed8e5df876e6300b7b5f44bbeac13400c9d1d148a97e32a00c366c79545d9fc900c93410e3449a0de00c1c98c85b5daee700c7614421fe858c600bfd4b54507a858e00c54ed3b049e3a3300bd6eca67f04ef4300c1a3a7e894e96cf00b92cfb16d7bb01a00b96fce4e46cd1c200af50508b8529223⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,94886,0xbd01a27b87d2abe000000000000000000000000000000000000b96d4393a69d089000000000000000000000000000000000000b357bb4a6a3e44c00c50508ee1f2c8e400bf94d5a8389db4500c358440fd95c46400bf014f979b6eee300c18b9325184535500bd0795a9106f9bc00bf7b67710c2b53f00b99a65d6ccfd00f00bbe8ee7bf6cfc6c00b52c693a476d78f00b3af84fa1b61b6800ab23d5cb49d0a96000000000000000000000000000000000000bd13e4a6f13cd33000000000000000000000000000000000000b990d2d33d36e75000000000000000000000000000000000000b3b1fc26b9ada0300c71060f178475de00bfaba93bd27a02000c5673a0509ae68c00bf10e26dcfb52c600c39cc3ea14f337300bd1a04c42643e5900c18be44fd5d2b6000b9bf2c99e73618000bdfe2dd919e98e500b55c1a2d66490db00b5c245a179d255800ab8b45cdf899085⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨809,94892,0xc33e12c8ad82e1500bd005e224d74bc700c1a3693190637b200bb481c5c6d10dd700bfe106bcee06f1700b95399d7304443000bdc84e1ec63fe4400b70700bbdc435b000bb19ab622c238e700b16a38a10ad727100b1e741730e1ec6f00a79c7a978eee58f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨469,100127,0xb5b0dd1ebdec42000b5be93007ddba8800b5c794312194a0100b30a4e98de1336a00b332e9e2f5df35e00b34a0cfb0c6d19176ab69a74ef3ec09700ad6fcef3d9cdb2600ade4f93adad14ab00bf219b81a5ffbdd00b98a2b4666f763400bd69d5478f1f8a700b7dab33e3b3797100bb895bcdcb9fcd700b5cdb6b3d22884700b9616f3f977509900b358bb9053bf0bd00b59dd745cd5080300af1656fd175df0600ada2876626f3b3400a52cf89c14852c6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,100945,0xb30bedc2db0e1a600b3138c86291de910000000000000000000af5d5e57b81c72300af8dce5f3fb2e240000000000000000000a9172d189ccd6ea00a9fb9e4fcc1c92900bb65bf842538a3b00b5dfcd9191c1cbc00b9bc333041775f000b51f99f22e5e19e00b7e34955c7381ee00b318daf4d7054fd00b5bb1bf64e41a9b00afae07f56c1f6b300b317d991f2c61a000ab6292fb158a15b00ab0e8d67ad1a99600a172dd515ec422f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨363,100997,0xaf55bc3e0fcbc9a000000000000000000000000000000000000abdf44ebae3249f000000000000000000000000000000000000a5d2886a95b581300b7bba95afee23f300b3273c8ad1b060c00b713c06d818402700b162dad6803091600b52d926f6e2243100af5cfbcae271ad000b316c42e8f3548500ad09e8c3805ab6200af615173d48d02900a78473fc7a2400500a746f4272c1ac4f009d9a5d313ff61c4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨434,101246,0xb5176af6204cb8600af7047ef9a62cc200b35a220b32916ac00adb8ce16ca34ac500b177c5fb3e62de100abac9befe0f632a00af541b3cdf6932a00a937121f42e3ce200ab962e215e0c5ff00a37da85de52871b00a371388c62e399900999902fe6920f8e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,102429,0xa7dfd379f480b6400a7eefe2c89a764200a7f8f437fc87e1900a51c5d7822c004a00a5485a3aa1bead100a5616a74d09e584769d686e6dabe74ed009f76a54400c8b1b009fecca581f84bd300b16109dd1dc0d9e00abca51faba756ff00afaf0b19170bef700ab0da93d4c0355b00adc97c05cc4009a00a7ffbd8c0de64b100ab8f71c80f6ade600a57151f6ccd71b200a7bf68d6be5cbb900a11a8c4ac216d2e009fb96b0127cffad009732f3b40d3fbc9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,103357,0xa5272e7d8189b7600a52f9f5fad1db530000000000000000000a17419c220d636e00a1a83dbd461575000000000000000000009b2b4b8d60635de009d09489547f834a00adb1a023d01e53300a91681ccc3c4e5500ad06d08959a2fa800a745c2d1d2b34d000ab169e92de0945f00a5358014e72d3bc00a7f02557b889b0000a1caf09490b781100a52eca227ea6652009d6f3ede98baeb5009d2c845f527f50800938f27e16b0babd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,103426,0xa1775fa0fdaf3050000000000000000000000000000000000009f00b69c93f42a500000000000000000000000000000000000097fd97cd7fb34cc00ab0b331698acae500a554ef88b36dbe800a9444ac11d4584200a38fed5ebad2f0d00a759efb76fd350c00a17f6090bda9d0100a537c604a15db9e009f1ce53b4f13a5400a1825d937c37a2f00999d79cb3f411c5009973ce322e1ccfd008fc6d972ca8df5f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103528,0xa74e9e196f9613200a1a76f24b366df700a5957cef25c517b009fefc9b7c0fa34600a3aecfd2ac0e6ac009dd7fdc42cb824200a17e687dcc43651009b510d016973bea009dc3c41d545a9510095a50a968e3203c0095ab0f918584948008bb0cdf4c0f7322⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104165,0x9b0105dd590079a009b09048db7a123e009b0e5a69302264800972c34abb70863900975a2cee843c47a00977429c5d6cbeed008f0481790ec0d8e009174d707cb607460091ee615d27ed9e000a39388c81de8b4c009dfc8a9502980f000a1e3ae320515cd2009d25afa8cca331b009ff83c4ee63d46a009b11e2eca4189c2009db0b12aadf3c470097847ec28e5ec270099dc08eed219d0800931dbbbe51f50f1009124fb2a8b96ca20083dec77d131d57a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104784,0x9721c782b2c5ea900972a9f7598739630000000000000000000935835bd19811d300938e6e22e7c2346000000000000000000089c531f7643fbd4008d847d214d87d5d009fc6ff990abfa87009b1da543de0b3b5009f0f32bdbb4acf50099485336b5e2ab4009d19e44b4d56ee0009730b14f44387fe0099e89870097ad310093b1f9ebadba4250097189fdea070dd3008f2aa139946b68e00894e56d5c05e8fb007d24fbea8db8dde⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105033,0x9347b7df3563de90000000000000000000000000000000000008f90b2c5014bdf500000000000000000000000000000000000085c6cd2ecc79047009bfbb4e48e8cd2a00973e64f6b3bcb19009b2db40939f25d500956cc4806ae5ef800993804c84f2ae4900934f90ade63b03900970ad98312610f7008fc8bdf15d8fb640093237e97b4587820089c609f38e8153f00810f7980c0bb29200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105884,0x9916c0012d69d9600935c7040ffd80120097476984e9c53cb0091893acd59776b100954a6620673e875008f5c6f0193e296800930ad24549f831f008ba26bee5d461e3008debd848d8db66200830847f3be3ca1f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108292,0x8b22052042b2f87008b32214aa1b2234008b3b40684cc38100085a893338ac503b00871b9187bbb5a9100873ea953fbaab680079468e84e5e9ca9007d8f546e4f551d6007f1155ff8ff7a56009524104be875406008f699ebbb7cd22300934cbf9934e3587008d88e37f6b2277800913cb87ae911165008b4177820d81367008dc7d691abdc3d5008754d4dbd6b61c00089270d004457db5007f3ce3c7ed567f70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111570,0x85fb800af9a560c00870b6f366fbbe1e00000000000000000008151ad0250bb6140081d4ea4ec0424d7000000000000000000073ebf3e5cc20d9600799bc6c3a327bf6009119088997d69e9008b57874c07f5e5e008f359d728d166050089673b7402a1bd0008d19c0a063b15a400871480cc04492a1008984b2e8ee9eaaa008312dba0ef43b1400850f0d761ca6528007b46c44efbe5c920000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114210,0x81b8ae369a734710000000000000000000000000000000000007d3d90f05bea5d00000000000000000000000000000000000006ffb4949b6c9156008bf870c6e714ce20087312d1a484ab5f008b0f1f7959adf24008536a712b7c3b300087df3556b31f0b00081cc94af8d2223600854315cb32d6e77007dae787b154c987007fdd685e2b82f710075ec44ee38ea2ed0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116166,0x87af48df100cf52008302f835855032b0085c713db3e41bf800810225f23156d67008387ef84950cf2e007d70c863c5dea27007ffc6ce5d55fa3200792a6e7cdc31ee1007b673c1578ca596006d2f397c34cfd600000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 11876978037289767787072413076361335808486112262766842385661717118

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
