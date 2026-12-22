import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,56,27⟩
def factors := Factors.ofNum 4291 5303 4473

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34d1917bca7bb900d34d1917bca7bb900d34d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨62,65538,0xd5cd74a7781e77000d5ce330aec8a9090000000000000000000d72a54987eaaffd00d72ce8a483a1b8f0000000000000000000d74a46433a7cdcc00d75e1618b7431fc00d90cda186c6125500d5054582730e99d00d966d7fd0ebfba500d55cdd97c6fdc7800d9de63fe486977500d5ceb4c0c9c0b3b00db3ded284536c3e00d72e8b7c193f8d100db9e3ff0146e03400d76a3619e35cafe00dbb660f5e59f45100d1a9eb94d85a67c0000000000000000000d7269d73c3fac1a00d72718b2b5801bd0000000000000000000d77caaee9be299800d780017aeb8fc6d0000000000000000000d7a4077c64844ed00d7bdade05a3f3e400d57bc0d55c4d02e00d54dd210cb01f8c00d5fad2933fbdc8d00d5bda142a732f2400d751b011706fac500d7276caa27caff600d7c03b13f83dd5800d7821fbee8544d100d9221037d8f3bd000d7cd608fdec796d00d91eddc582b864b00d1d537a4a603ca3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨80,65538,0xd72c2acff07caff000000000000000000000000000000000000d70b217009b7fde000000000000000000000000000000000000d3f982b2982640600db2b3795149f01900d713010b9b101c300db44edd805c9be900d728aafa84349c300db52eac6c8b23e100d72d1ce956b044e00db47438594ebf4500d70f633d41b206f00d9fcd8eccaf3fac00d5270fce566b12300d5f04e0a9db564900cf12d2e265b3e86000000000000000000000000000000000000d77f3c52a987020000000000000000000000000000000000000d754a5bc26a5d99000000000000000000000000000000000000d53f16733b2aee300d7abbef07fb8a7e00d75f60a45b465ea00d7d1242fdc29b0e00d77af83595c898200d7e5efede2d09fe00d78075c36bc86a200d7d663ed33e304e00d75a28ad47cea0900d76d1a3226841cf00d575dc66e2bf2a900d35276e1bbde60100cf52cbbf56fa030⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨197,69130,0xd7bde71a3d3e8eb00d75b68d9372d44600d79d1219448989100d73bf02ef284f1400d763ea5d2fbda4e00d7017102dac60f700d710d2513df1e4600d55d410d9b9655e00d53b5791be02cde00d30bd53a672904c00cf94743da05f19a00cb03cdb49a3463d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨328,76436,0xd3dd6dc1be19e8b00d3e689e016c273300d3ec858b4a2a35900d1d80c6e402dc7800d304b7b694ace1200d312c99dcfbf4b700cb6dcfdf364f50e00cde86c0859155c400cf471ede41f679900db01834149ba23000d5b2acdcc0020c900d9aab7398020da700d5607e809f0760400d94251e6bc811c600d3f0990f4cab6e400d7a672c91d694a100d31bb7414db764800d58f79ad7b6abdd00cf79dca77967c6a00cf23ba4aada61db00c58b1299bd6ff9300d3dac1c6e932f7a00d3e3dde541db82300d3e9d990754344800d1d498e508f8c7f00d302fdf1f91261500d3110fd93424cbb00cb6108d3d09809f00cde20882a639b8d00cf43ed1b6888a7d00d77650c3d422cf700d5b0876bc70acba00d7375edc5d372d100d55eb91b9380dc300d5d7e6795e8074600d3eded1477c47d300d536cfec441857600d319fd7cb21ce4c00d3275b55d464db700cf76aae49ff9f4d00cb942c44d16d0ef00c579052cd24123f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨460,81629,0xd189b94cc4aabdf00d190fb52ae5ccf60000000000000000000cf694c861ffef9e00cf8cb1841c02e630000000000000000000c92214f9b56391900cb3cc45f6f1adfd00d7f9e05448c3b4900d3a09c9c082b42100d787a26b7cda71f00d33aac648e4171000d711d776ea337a900d19600b5c822c3100d54a51bf04e921900cfa40ef87d64b1a00d31b096f242666400cbc859159c7dccd00cb1879b31bf1c8d00c1de304f0cf27220000000000000000000d184b5c7f73893000d18befe54e082630000000000000000000cf62f892822e10300cf863a25cdea9500000000000000000000c90bf140e43a5e000cb30b6a0a346e7500d571570fb72d28300d39c3b1b67354ed00d51f3435b845a6700d33730266edf27a00d392e5d9a8fa7dd00d190efe513b250800d1e86ed3d0b9c7500cf9d8120ca0f60700cfa492f4db33e6d00cbbbb12f0ea278f00c7964cb70318e4800c19529a71a0acbc⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,85212,0xcf25e5ef7b6dd06000000000000000000000000000000000000cd024a16974c0d4000000000000000000000000000000000000c5ecfd1fb411fc900d5a771e4326b75300d15710ac6e3039500d539648e096c2dd00cfedf00b2ee8d0f00d39ea628f87556100cf2a70f8b0d6e9c00d1d236b77fa8e4700cd182f739073b4f00cf655d433ecb83500c7d3972926fec3200c751f2d61bc7c1d00bddd4173e0559b9000000000000000000000000000000000000cf1f24b21aa33a9000000000000000000000000000000000000cbf408441c1653f000000000000000000000000000000000000c5b89c294e5ca7f00d33612af80e313d00d150f0754359be000d1cd37a57dfc5cf00cfe458178e8b98f00d1322b0cdf6353f00cf23a40cd0fa97700cf5a3ef729e692f00cd0fb3938bb197700cd0b30ea072eca900c7b63446ae7714f00c3ef0ad4c99410200bd88100cb988f9b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨463,88249,0xcfd0d44089cfe9400cdebfa4efbf9a7900cf4d06aa4ee74d500cd5282ae093068e00cda41c166db8a3100cb7cee6c1e3affc00cbb9550a153430f00c93ab0e2b2d010500c92a65ff844487200c35dac9a3b3f56600c10dae18436d41b00b9319a49ea140a6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨318,91359,0xc7a6f005d2e743700c7b46ad0b6bb17a00c7bd453276e869c00c503968739d1a2800c53016568cae8dd00c549713c659c0986ebd072299b2bab7200bf427b3722514e000bfaeb9b6aa908ec00cf9e7cf44ef731900cb467802480640c00cf1afe935284ea600c9ad6234b1b9ca400cd4e36b04129bff00c7c34d4494bccbb00cb3dd7d913a78bd00c55988207f4b63d00c76618ac34d659900bff0f8c4e0256cf00bf14d99603bc3aa00b5b3a520c34027100c7a7fa5d2283f7300c7b575280657cb300c7be4f89c6851d500c50484ac5958f3800c531047bac35ded00c54a5f6185235a86ebd0c52b92fe30c300bf442b4e37c1a9b00bfb069cdc000ea500cf0e4fde379af9500cb4723dfc471d9d00cd7377f1351bad900c9ae47fc748091400cbb910d3e57d62700c7c4579be4597f500c9a80ae1246fe3600c55a76459ed2b4c00c5ea6d4446b995f00bff2a8dbf595c8800bd766df77539cf800b5b81e2342760f9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,93805,0xc3ebcdf9209a7a100c3faba31c2f08800000000000000000000c1396fcbc9365e800c16beeae43c228b0000000000000000000b9c292f81ce2e5e00bbb2f8c288816d000cbfb90e0257cbaf00c78b77b615c2dea00cb519592503a53f00c5fa294e1817bc600c9848f4cb2d2e1700c5028f56ae7051500c76f82aff906cbe00c18d9b1ca2b0fd700c3c5675fbdd4fd900bd34f2221dcdf8f00bb85a5835553ec100b32540a6c4752d50000000000000000000c3f74b2f571d82200c5031ec85aae56c0000000000000000000c1435b3dc946bb400c175ed37de3ab420000000000000000000b9e1a2d4a3f4de100bbc734d12d2cf9e00cf232cd0560159d00c79371e54839e0500cd8352d3f6fc6bf00c70240db565ec0d00cbbdcf49c7cbe3600c508531f4398aef00c9a5a8b9567fc4100c197a5c3bc92b8e00c7041a99708a9b900bd3f38e367d0bd000bdbf0e7e470e61900b3254b2e7a472a4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94810,0xc123df65010baed000000000000000000000000000000000000bd96b92064136cd000000000000000000000000000000000000b7753c66dd5fd1e00c9297e850abd05d00c3cd86288327e2a00c7884253becd31000c325115021f853900c5c179e16455ebe00c12ab5f52a94c1b00c3abe85c04e1db100bdcaec0714af5f600c10f4091b5a2d6c00b94624b8e067f3d00b7ca265dc19220800af29f18c631200f000000000000000000000000000000000000c131f79436b3af8000000000000000000000000000000000000bdb1575fb8f35ee000000000000000000000000000000000000b7af98d64fc23c700cb5553a134ea0f400c3e01007f0961cc00c9c20dd98591fc500c3316679990936a00c901d9c748eb3a600c138e688dc7d29d00c5eaf48053ba02000bde6192c18f9ff800c33737dd2d9decb00b96770fba89616600bb06d39a70f7b0300af8297ba678ba20⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨925,95113,0xc78b291051b745600c11c1d5f83a67c700c703ac2fec82d8500bf693ea344b808800c52812e83474d9e00bd7147f260ce8db00c31613143ddafed00bb1736dbd79473300bf51363b824b47a00b56b129b85e767700b710578e7f86c1300ab86eae5792c7ca⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨521,100852,0xb9ccd4fcd87e8c100b9dbdb202bc2b4000b9e5b928ba25c5d00b713243768c804100b73e7911a793d2d00b757299fff7f0656eaf6469a879da6fa00b16cf735624f36800b1e2b5435de2f6c00c33df54cd00bb4a00bdaf6ef0c06adc100c189e0d0ed53cb900bd0141d545c1f8b00bfa6d97415f912400b9ec7220f55107300bd74ff7caad068d00b766d46c570e09c00b9a6967089eeadc00b3156239c8c13d800b193e7ea958113700a918ff4e1bd4dec⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101749,0xb7161de5682abb600b71e4f956e3e00b0000000000000000000b3603e373e7b49000b39334e3277fcbe0000000000000000000ad0c89c9bb4ab5500adee4738b33515e00bf7fa58ab57b22200bb0014e8590076300bdd80490a4a3bd800b92fdbcd21c2bef00bbfb0995ec35ac800b72404ee391f05600b9c8e4dbd1be0da00b3b5225fe13575200b718dfa2fa7815a00af5bf635991f7ba00adfc04a8c4554dd00a54fb1d2784aebd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,101796,0xb35a7b06f59c28e000000000000000000000000000000000000afd9d8a51645f70000000000000000000000000000000000000a9b5f4c9fa7a1da00bbcfa1f0edc88bb00b7332328b19934600bb1d99ce65f384e00b56d83f9f8b4d3a00b93498c360e167b00b3621e087084dd400b718d020c335e0300b1082d78c8508f700b35ba92bdb27bbe00ab73a33a4e64e8c00ab29b79c9caac2b00a1684afd63472b8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,102000,0xb91c926f0dc427d00b37579018bc407700b75d8f394e73b0300b1bade0b324599500b5773017683cfb700afa8792cceb232e00b34e68d21466d6b00ad2d28f355d50ca00af8583597378f3c00a75f1267089f07700a74260f2003a5a1009d5595588fef587⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,103180,0xabcdb41c13a3a9500abdcb95783762c800abe696c7c5a2f6b00a909b4b497a82db00a9344ab1800a0a400a94c8e7f51eee686ea131b0cc9de21dc00a34d03847755f4100a3b9b0c66fe6ae300b55e68cfdc545f400afc4d8114c35d3600b3a835aaa523d5400af07e9e9c47cde000b1bce0d0d930a3000abed4f583e65d6a00af7ddb45156e9de00a95bf449106cbc000ab9e3fd4893332a00a3fc339dcc855c600a36e3b2dfa69c920099e3e94aca899c0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,104164,0xa91436de2e239b100a91c6af6695a6c30000000000000000000a550f8b1b5cac5d00a582ae6459ef91100000000000000000009df34b731268392009fc7eb5dca8649900b1a39bb3590959600ad0c13fad219a1900aff807bceba951700ab3661a8ef94ad300af07c5171794a6e00a92221f11492c6e00abcd4fc3ba9dd9100a5a3c934b4d8bac00a910eece89671a600a140a80f0ab370f009fe59637d9aed91009732c198756b838⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104299,0xa555531fb442da4000000000000000000000000000000000000a1c41811221c1e20000000000000000000000000000000000009b9c267f115043500adf72c726f3073e00a93f3270f77f6a400ad2e5ea555e524f00a7725a7d411e26400ab3e2d4a1322fbf00a55cef69aa56feb00a91961cc5ff616d00a1f8ed0864222ea00a551e2f10680b00009d59f8b6794f75a009d22528b626816b009351b32065f232b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104465,0xab320a2f06f919100a580f2ad437bfdc00a96efe6917879de00a3bd7a155fc909900a7803b3e8b2c83700a1a035a5722004000a54dff1e9b3a166009f1fe7854b05e9700a17c4f7db1c63a600994ca4927dfd95500993c97cd8411606008f2cabf42781736⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105192,0x9dc8bc7bee0dda3009dd6d6175017b4b009de03ef616f0779009b081070caf5da3009b2f54bc1e26e3d009b45878126df7f00093297234e2a12d400955460e497872ad0095b466b5448acbb00a770915af7e073300a1ce4b6846c8ab300a5b5bc3aa826a2a00a10845c90b2ee0200a3c2f7b01d02186009de67a30cad5b2200a17cf79b926e458009b537ad95426f33009d9b1e8d947b2fe0095f14d9c81922fb00954a9bb9b099966008bb677697410f83⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105497,0x9b12be7f57194dc009b1a94bcbecc07200000000000000000009753175aa7da849009781fcd1f9de37100000000000000000008fe76af4d7df9e90091da3440ca12f9f00a3b0340b91d24dd009f0eb9c292c4eaf00a300794fc1657c1009d35cdffef8a70300a109f373671c9fe009b1ff579017861d009dce2a2fb6458ae0097a0b762388cac2009b124164d9d88e7009343b85827d64980091bfcdc8970fd3000891c9af4192e77b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104942,0x974a4b65ccb081900000000000000000000000000000000000093b3f3fa13563540000000000000000000000000000000000008d4f9134d7824f7009ff217d2972800e009b3831b6cad6d86009f29271e9348d85009967b4f5a6339e0009d36ee8f0069d41009751839783d2d80009b11a3fee127ebf0093e668d769a29c20097467099dc4aa44008f43ca10055995f008d73beb2243148b007fe150b0278eb65⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104775,0x9d191a496bb79d400976034b43fc7bde009b4f369bb6ca6bd0095951a76dd6406b00995c375ce2b667d0093765bc55c5c6f800972a36293f8ad2a008ff5e1ac7fc043d009341e2630ffcc6000899de922548f63d008557843d6f9568e007925ba30ce013a7⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105995,0x8f5da4a43614b56008f6ef3a95591911008f78c084f535b00008b4626be8e32cd0008b9ba679524520a008bc5be36ab768f2008109f837a61c54600853b45aa7ae22980085aea7682161a7a00993755e9d8e16d00093842c53f0a991800976cbe184a97b070091b469269478f7300956cfd353a57b25008f7f6e011654b2c0093224303dba4769008be055ce8649746008f04e6cf56ed7e70085f2ddee02003bf007d11b745e45df8000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107908,0x8b6108ae2b0dd3f008b70bab996c67f10000000000000000000874a9069a382d8500879f40c704937f100000000000000000007b90addd2b783d800814519493ab4bad009546ab88c10e2d3008f943901a5be51a009377568793ff6d3008dbccc9da0d61ee00916f10e000d060d008b7b2640a238706008f20bb32ce66b100087d37d68c55ab55008b179f4dedd3fb80083016b1f34337a70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109152,0x87670341dfa2f2d000000000000000000000000000000000000836d3e5e0148fb0000000000000000000000000000000000000779d2af6c7029e3009149e5f05f6484e008b9639c13d3487f008f76d0c3d1e346c0089b9dff8dd94bdc008d6a7d725920b99008773871591ecd5d008b1b68b5ac6085c0083bc0d6f3fae7e300871563ff79fefcc007d84a5eb38b711f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110100,0x8d454425159d60800878f09c81cee7ca008b6db6c6de8f7330085acbd6b8d23fca00895b58a3a80539400835e8e9b6543f59008704c618ca7da0f007f74b6f6eceef120081c2d45356d8adf0073edeec25ad6adc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2226241594005228140114500727019107503607881787416286985741863050

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
