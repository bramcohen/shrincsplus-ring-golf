import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,54,27⟩
def factors := Factors.ofNum 4297 5341 4484

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34f7c238a8bdf900d34f7c238a8bdf900d34f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨65,65538,0xd5cc400a825fdc100d5ccfe6df6cbf5a0000000000000000000d7297cce537e93500d72c10da58754c70000000000000000000d748fd82117bdc500d75ccd578e421f600d90c2a9aa88448100d5049b83885268500d965ed10074b18500d55bf9ce049f22c00d9dd25ec22f820300d5cd8023d40218d00db3d0f2317e87f700d72db3b1ee1320800db9cef25f359f6700d768ed58ba5baf800dbb3f99f9f70b7000d196fea9ab659a50000000000000000000d728189df7a2f5800d72894beff429010000000000000000000d77e8117411795300d781ddc32d508c70000000000000000000d7a5a44af9e0c2b00d7bf79bc8aa409000d57d7fc8e9e723c00d54f85aebe743ad00d5fd261f342211100d5bfe598a66b97900d753394e749fb9a00d728e950798423e00d7c23581271e01900d783ffe9ea1869900d92334c7703b95d00d7cf493811f51e400d91f3659ec9fada00d1c2dbdfdb8114f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨85,65538,0xd72a1402684fe4d000000000000000000000000000000000000d708be2376fb109000000000000000000000000000000000000d3ef1e4be33bce300db29824b1699d8100d7116b026e6f66000db42f733b7f9d1a00d726d7f4f70600400db50a73b7d4116200d72b058037bbde200db44a2019c1567000d70cfd32186d16f00d9f6ac3f5c53e6900d521be9e6ae8d5800d5d6b065c1ea68d00cdff49771e8f644000000000000000000000000000000000000d77f7bd9e29c34b000000000000000000000000000000000000d75432179ee86b8000000000000000000000000000000000000d53af776a5c18ba00d7ac5b8312de54b00d760068f90ca54800d7d1a78b80d15ea00d77b85a10e9d0aa00d7e62b2c1df504100d780b6bebfa42fa00d7d5fc3d1df6a6800d759bb90e2ccea600d76b4d8bf6e85c600d571f97ced6a90800d34338b7877376800cf3d8f3a7ddcf76⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨203,69187,0xd7bca05ce33e38100d75a624466f108700d79b6b97d3723ed00d73a96087aa080000d761d126d2709b100d5ff6acd769c86200d70e4273f05c83400d5591be38aa1d3400d535ca6e1ce35ae00d30441eaea1602a00cf79a8e475b475e00c9da1dd89c4ee42⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨324,76563,0xd3d55b8302dbcb400d3de67eec55707b00d3e4594aadccb0c00d1cbd8c7fd90b2e00d1fca5b8c335fb200d30c3a03af9893c00cb565ce91a4d02b00cdd40e634491cd700cf3a97b7eddf4b600d9fe1018f4e44a100d5ae39c8532da9300d9a5bbd4f3dc43c00d55c11d56f7652e00d93d8d9f8aa419600d3e865c88e63cc600d79e136ef8a0b4300d3150c868e0f1aa00d5839fd655b87eb00cf6be619636154e00cf0c16405e74f1c00c56c2b6b815e05300d3d2da503e6de6600d3dbe6bc00e922e00d3e1d817e95ecbf00d1c8a0b35959dcd00d1f96da41eff25200d30a9df95d7d28c00cb4a9491b2e1c1d00cdce2a3790dc2d000cf37a5a214047b300d775687c787200700d5ac348286ed1f100d735fdb7df2d87d00d55a67a3a33601e00d5d45baecff8afc00d3e5e495c9f5e7800d532f11152cc13300d313707c3bf3af900d320d8c5c332eca00cf68f403898684b00cb769a1f8a6a74600c55c44e3a1ec85f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨450,81804,0xd17f35a62d6804800d1865cc98066ac60000000000000000000cf5c90e81b5318d00cf7f46a3332162a0000000000000000000c90e134c217a84c00cb2ce5d1ed44f6700d7f09bae23faced00d398a45257fde3800d77f7b5a92d033600d333c6c96cc7b3300d70b2cbd9660c5900d18b4fb9e3eb26200d5409fbe1410b9000cf963220bf735c400d3106cbb127739800cbb3e9c9776841400cb02fc6a56cb0b800c1b61f862380e060000000000000000000d17a8f146b06ff900d181aecdcd24e8b0000000000000000000cf56bcc733a94b100cf795179ba006bb0000000000000000000c7f3f4258e3dea200cb21f0efd8e2c2900d56d3a1282807e200d3948d14f42d21900d51b4c13b5c4e7600d33087b11bc3cc500d38c00b2601905400d1869cb122b95b800d1dda64e2b1a16700cf9028010a2c4c700cf97eb61ce34b5700cba866c08361f9800c77f1f8f34a70ac00c17596493f08785⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,85397,0xcf1b886317994d4000000000000000000000000000000000000cbee757163c6fbb000000000000000000000000000000000000c5c8b57d194f78100d59be7fed5a220900d14d6cb8d898eb200d530133d0c2311700cfdeb37d56c9a9d00d390e9f4dbab2e900cf1ff8e13a228e700d1c09b3979e6acd00cd0c8e41afea6f000cf551a0e267b0a500c7b8f240e400ede00c735d661d7a86f100bdb07e4460feb1c000000000000000000000000000000000000cf1555480f55bb3000000000000000000000000000000000000cbdf612911f0eef000000000000000000000000000000000000c5999889c42c27a00d32fd53bd09ab5d00d147c25f9a52c8600d1c2cd36e43746200cfd5dae42e9189a00d12a37823b839e700cf19baec4b53a6f00cf4fa7fb52b2d8800cd04d24d6b31fa800cd00fbfb157ba3900c79e78c070e1cc100c3cd6b811f480ce00bd65f289771fba7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨473,88428,0xcfc3863362fd06900cddab0cb1933ff200cf42b43641edbc100cd45c3d4585b34d00cd95ac0e4151cad00cb6d0ede1fd8f5500cba7ff40ebbc5c000c92b63222a7c8a100c91bdf064ef5aac00c343b9c29a113b700bfebe77787ad28600b910ed18f10a76a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨326,91548,0xc7917218c936d8b00c79e5d189f28f2600c7a6d909ecc4d8600c3e723f8ecccb7800c51de7cd324f46300c536070a7797d326abbdc17e094707d200bf283b7602f0f2600bf8c719ecac113600cf8d07d55399c3700cb3873862c4886200cf0e68ebcbad96100c999cb824c6dfe000cd3e2c7071d25db00c7aca0c4ca246a600cb2ccc9d150881b00c54555a057a505c00c74e36bca46f32600bfc9c62de564b2900bdf0552911e3dbf00b580982eef0d57500c7926e40b2c7cd800c79f594088b9e7400c7a7d531d655cd400c3e8e407a29be9f00c51ec7d48d36df700c536e711d27f6c66abbe5ad09a5ed7ad00bf29c94e524675100bf8dff771a1696200cf04033574c07f100cb391717eb6e3e400cd6474c6c9c32bf00c99aa5c467ba91500cba5b4b2f967ffe00c7ad9cecb3b55f300c9931a5962d5b1800c54635a7b28c9ef00c5cc2c044196e6300bfcb540634ba35500bd513a2e1e2964800b58495cdc0e760e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨390,94024,0xc3ce2bcb00e9b3a00c3dc61ed55dd5c00000000000000000000c122b17bbd6f51300c1527611d54a6230000000000000000000b99390617e9868d00bb8c23822346c1a00cbe20ff2935a46900c7773a6dd77304d00cb3fb82416be93d00c5deb287dc874e900c96e6aeae809e4300c3e647f26fc6d8d00c758449171d775600c1725315237e61700c3a364cba8fe9ab00bd1a8614b88595200bb5969deb7ea06800b1ffce1eddf2c180000000000000000000c3d8bba5a7568ca00c3e6f79cbe63af60000000000000000000c12bc20a150c0bc00c15b98960fa00770000000000000000000b9b0c17e92b1fc600bb9e61682fe61bf00cf15a99784879b900c77e9a1c1fa620100cd704f3852d37a800c5e83dac5ad385900cba61adaab5da5500c3f0e19ad9e130f00c98c96bd2c8c9c000c17b80ff051603000c5e321d53ca58c500bd23ca8767baac400bd8de89db90d6f900b300cf509db95aa⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,95063,0xc10f87bd1ecfb14000000000000000000000000000000000000bd75ca4cce93570000000000000000000000000000000000000b74c5919a77e27900c917e87a0eb22bd00c3b1c094849e5c300c76fe62ea76e4c400c3126deb77ff3d700c5a394a0a870d2e00c115fe6035788ee00c38cb9eb314978b00bda6dfa898eb36800bff13f63b6b5bda00b926d642791005a00b7920743605a59400af0322cdd118932000000000000000000000000000000000000c11c5578ee17de0000000000000000000000000000000000000bd8dc6f1b4debef000000000000000000000000000000000000b780b6136b1e08600cb4272a6db7defe00c3c2b9ccbb6afb500c9a7cfc22e9067a00c31db0309a5a8f300c7e358ef330a38700c122e29129f2e2800c5c9050c97bf0b600bdbf5f4075ddfdb00c31e68b6fb1926500b9447377f71671000b9cf20adf5b714600af4f3e20722ace7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨933,95387,0xc77192b0b6ee65e00c107e9111ce337b00c5e4156a950f3cc00bf4e3e42f5ef2c900c512a027243393900bd5372559c0360000c300217e64eb04900b9fb9f85bdbef9f00bf32ec55d77f08f00b5417f109c15c2d00b5dc233ac7df2b600ab4ce3dfcd3f8cb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨518,101261,0xb9a3c648e6765e800b9b1a48ad1d45c700b9bac03ff5b411700b5edf9926afae8500b71e7ca3324428c00b734fe3b86b74456aaf36c61908f29db00b1406e03832be5c00b1a8d5bfacd3d8900c3267129eb761b800bd8e8f63ff92e9300c16b109f380468f00bbd8dc246ffb9cf00bf8345aca925a4000b9c0f4d39c09ab800bd5286de327602300b743465589d362d00b9795d4acc3249c00b1e8bb585206e3900b15d19a134861c400a7dbb44cdadbca2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,102156,0xb5f4967213a309f00b701caf1780b9930000000000000000000b3386bed57b364e00b366925fc47221e0000000000000000000abd14f80340142200adae49f1b4654b000bf5ee12e025833400b9d35547ee6542000bdadbd09089f0fd00b913d9969b9829800bbcab7b44b1148900b70704908c3a71e00b999d09413a802f00b3854dfbc60ca5300b5f0fe58f1d047500af303ecef487cbe00adb2662ffeed06900a51a581c12fa3a0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,102191,0xb3346084aa7cb4c000000000000000000000000000000000000afa07a9aa1702a2000000000000000000000000000000000000a977ed01271097100bba2cb14e69c4e700b714d8b8594321f00bb00da21334673300b547dd99faaf62500b913e35f340468200b33b4c9c693f00c00b5f2311372f760700afd1819ca0458a500b330ca39de71cd400ab416266577f42e00a9fa1e2c326263800a12c53fbf9448ef⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨438,102367,0xb7fc016684583bf00b34cbf9d5d2650800b736c0eefeba81100b188d023f3950b100b54bb83b4517d5b00af75ecf9ec9dec300b32583563e5aac900ad0679d1f309b7200af51f6a22b4036100a72b988963c358600a70dbb14db14840009d19f14cc1745c6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,103521,0xab9272cbf9f262700ab9fae20577e7c400aba85ed3d6ffe3300a7ca24ba345cd9100a90a2ffcc77516f00a91f55e20c027746a9fff3c3d4d700f100a31a79692dfb6bf00a377375dec31bb200b535611fb14c77200af8f349d373af3600b37524efbbf8d8200adcf5df6808dd3900b1854f779ad7c6400abae4a80627cb4500af4bcb8a69af67b00a92cc158d4b252d00ab6395f82a3379100a3aff9a43ddb5a000a3301889d115e2900998cae1a3187c08⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,104481,0xa7dd3bdf43dbeb200a7eb969664c2b0d0000000000000000000a52005db2084a9f00a54b258a1b224a200000000000000000009d9f70009fdcde6009f807f698fe0c2d00b16ec5a33dc15a500abd3ff1a05d642400afb70e4ed2be3f500ab0de2d40d7fe6900adc95e16227c5a600a7f596e011db40400ab8d6965e7fb1ea00a567df25d534be900a7d181b9890abef00a10f315117890bc009f90532156d3b0d0095f405cd52f9b06⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,104591,0xa5247c27dda5b95000000000000000000000000000000000000a17fe4d5b871a870000000000000000000000000000000000009b560d25ab1c55300adb3afbaf6cfa9d00a9140b9099dd55c00ad04fe27ac004c400a73f29f36e7f11300ab11758b62fc80e00a52b186f42a6f1700a7e0f0d35bc2e0d00a1ad81d815b409500a51e4742188e809009d2254f6521c210009be0969a444f9940093135bd56cc4151⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104721,0xab067ff2d3bb33000a549ef59164881800a939e9e4ef3051100a37ca24ec54b40000a74766cf3aaadac00a161e602d95db0500a51b1fb0b802a41009de5dbf99856ec100a13fa5c1f2523e10099134db7fbcd5d1009902d97f1729f33008de610dc631187b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105428,0x9d8109b7ed375fd009d8d06ed9ea150b009d95072a1b7f45a0099b92c2d7a184c60099fb7025133db7e009b10731ceead15a0091e6e5622e1cfb600951857c558c8af6009567d04c777bfdf00a7397f8e8fbb99f00a188f54d86d1c2000a5735dedd2403fd009fbff2f0000d4df00a37d28627d4cb0b009d9a5392194a98300a14038d668aed0b009b1c38901a8415b009d55f5ff00efaa300959a37b8d25eff000950c0e4e1b06ec3008b619dbcc5f249a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105729,0x99b9fe3899cee4a0099c73efbcf0526000000000000000000009707b4361adb21200972f1ac474392cb00000000000000000008f20752a6004a9300914e9a73019008c00a36345fe6d2191a009dbc14423dec7e700a1a3ae6427d42b3009bf96cb6f00a123009fafcea4a9501d40099d057a4daaf854009d728f656bc9190009748ed221da68ef0099ab4b8c5e844310091ddbb24b754ca2008fcbb05401e87d500831ef06a368ffab⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105532,0x95f66551007f494000000000000000000000000000000000000933afd682ffc4bc0000000000000000000000000000000000008b387f311c79fee009f87839bfe955a60099e92fc64022f75009dcf986478cc8880099174eacc554952009bdecc792234b840097012282e3099c300999c156d64c92f80093645db72638b740095d120fa9e02533008d939df84e206e600879f68444db9d9c007b5cb766db5af1f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105794,0x9bae6ed7511e53700970c9c5204896ea0099fadccd620fe2e009530589adc07637009901c16802334ed009311285fefc85020095a8f211f737639008f56233159b657b0091a21d969a9038f00876e35c138c81a3007f43e3601f2476f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107595,0x8ddc2831664b375008df56a8c1e045d0008f01dbe8b930e6000898520f2cf6f3c40089f9b31998688f6008b198b79b03d1fd007dc4811c72cd36f008314ac2384bf25d00837ac1d56f155bb0097caa734c9772ec00931c2fd8b017402009707abdc35d2d550091386640987c9bd0093ff46061fca4f4008f06bb4453fcd8000917f5aae60d881d008b2bac46ef936f9008d228e5838ccbff0083b71be817cfede0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110172,0x89bbe8733bfa3be0089d1ec5a1b3ad970000000000000000000855ef19feb3e8ae0085cdc3df592355300000000000000000007954d86fa177578007f1d4bc3904d5900093c8154fb1e5ed1008f17c02676bb97d0091fed321fc06a0f008d2a9a04835fc1a008fdf205498935790089e085f825b8dfa008d5edac235b7102008709068e1b4335e00892218aba7c4696007fc4cba56ed5bdc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112027,0x859ff8e854e72f70000000000000000000000000000000000008169a5b0b721a43000000000000000000000000000000000000755f781c620ccd9008fae46bc504d583008b0605d1d79494a008dd9e0871b600e0008912c06f8390b41008bb4a0c9f07450f0085b09d4ee99f2f000893ce1bf9cbb3980081cc7654e43114e0085118a7538e8f83007b5510943cb996e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113284,0x8b88dc7036972f30085dc27c93578deb0089ab5a692c6b1110083ec5b3aec3b48f008782a7e16569e3e0081793d8580f928c00850f44b9900d371007d64dadedf4deb0007faec1557d1f10f0071a42c5ffafe3140000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5307256855879047595945806512566691879102268732919604160759330875

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
