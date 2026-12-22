import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,54,26⟩
def factors := Factors.ofNum 4297 5341 4484

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34f7c238a8bdf900d34f7c238a8bdf90000000000000000000d54f7c238a8bdf900d54f7c238a8bdf90000000000000000000d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨65,65538,0xd5ccfe6df4e3e79000000000000000000000000000000000000d72c10da57298c7000000000000000000000000000000000000d75ccd578c7f48700d90c2a9aa77ece300d5049b83874a67500d965ed1005e7bb900d55bf9ce033845900d9dd25ec21148e600d5cd8023d21a0ac00db3d0f23169f8a000d72db3b1ecc760900db9cef25f19a94200d768ed58b898d8a00dbb3f99f9d1081b00d196fea99841e97000000000000000000000000000000000000d72894befe045c9000000000000000000000000000000000000d781ddc32b9ff62000000000000000000000000000000000000d7bf79bc885829100d57d7fc8e87316000d54f85aebd1bfb100d5fd261f322889400d5bfe598a497a6200d753394e7347c9a00d728e9507845f0600d7c23581254a10500d783ffe9e867d3400d92334c76efd62600d7cf49380fa93e500d91f3659eaef17600d1c2dbdfc28c1ac⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨176,65538,0xd7a306d93a2535b00d75a175c3cd88c300d7c750a6bf26e7500d775014ebadd4fa00d7db1a5cf55ec9000d779dc00570fb0f00d7caeb8f5533cc800d7531d8787731e400d761cf8050dcdce00d567a26be5dbb6600d3304d2e6eda4ab00cf28bc2ac007c71⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69235,0xd5e24bae053fe9900d5e8fb29702405b00d5ed5f36e02b47000d51de8fe159c8eb00d535e2fa926565c00d5438c51d3dc5bc00cf2944dc458192500d161c056fa9494800d1d1142707ddff900db836cea202850000d752b00cc4d167a00db6492304e3cfdf00d732ced298f01c700db3066756c0fa4400d5f05d0617358a900d9cae08105c6f8d00d54c379b5292bfd00d9029261f129c7a00d30a9b23343245600d31f7d72e07c2c800c926581ce0860dc00d5dfc7a07c89a4700d5e6771be76dc0900d5eadb29577501d00d51c06ac165653700d53400a8931f2a800d541a9ffd49620800cf20c5b3cb3ff0200d15d80c2bd73c3500d1ccd492cabd2e600d919b0035d002ea00d751183729c474800d9040dc2123842700d7315673c4655c900d7bd4f04e501b0a00d5edd8f88e7f45500d7510b78bb5ce0900d54a5549534c84900d57c94c17ffcabf00d3087b5915a1dcc00cf8734a14ffe32300c91618a442f07d6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨581,76631,0xd3ce6c5ad1aba6300d3d546669f85d910000000000000000000d1db07af66b291d00d300f90ce0396020000000000000000000cba625d6fba3ffa00cdc19e3747cf60600d9edbb3bf9b5c2b00d5a059784194bf600d99842aebdfcd5f00d551014f828227600d9340a04147e2ff00d3d9ffc08ca5b5000d794380043db32b00d30dc26b9b1602c00d57d6959c50aa2800cf40f4a9a89eb9200cd8c1aeec03f17700c5554e247ae042a0000000000000000000d3c8e58bafe3a1400d3cfb82519cd0eb0000000000000000000d1d3666ead882c400d1fa2a2e0f13ec60000000000000000000cb885437e18d99900cdb16669905e36d00d769781b1ecc09100d59c2d13b58f20800d72c146783e58b100d54d748429cdfa300d5c6367d5cf307900d3d46c6c374ecad00d52b646d77e27da00d309d230fe6b02b00d31b76ed1432a0800cf38724071e12ae00cb1c307d6bc963e00c51a4d5e0639499⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,81935,0xd174d59b7c4d575000000000000000000000000000000000000cf5ccb35e6d205f000000000000000000000000000000000000c95a3bfa172c41700d7e07a5f0bd30c200d38b3925f5fb90400d7724236981c04200d328d43f03ca64d00d7007843377a02d00d179d688319b2a700d52eb831b4311e400cf76d8c0f92305e00d1e81f4e7d814db00cb47956ca4f64d700c9d1f5cee1bc9d300c14611db8fb3b34000000000000000000000000000000000000d16caa8b12e8bc1000000000000000000000000000000000000cf5233b7d749836000000000000000000000000000000000000c9364737fdcc9ce00d56163481cf8a2400d38477cf3ded12400d511954277ab78800d323501b4123dbc00d37c54f17da234900d1719ed7ff1d94b00d1c37dcc9fc189e00cf6c01b246fc4a000cf6e2949f5f9afb00cb33764fbc99d6200c752e89f3eaf3c200c10c5f8ae744feb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨467,86201,0xd320f05528ab7f100d1334c50e36f0e800d1a7f9cd502722800cfb1a51d120258e00d112bc68fc2481300cdf732e880dc5d900cf28b46d329fd0900cbadbb6518139bb00cb9b716fc6db83b00c5e50ad3a1e8f9c00c36bc24f62a26b600bb9c3615b150628⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨325,90112,0xcb1d4768821d5bb00cb262e9adb39b0e00cb2c07841e9215200c762b59063f3fec00c79f79dbe28bf1200c7c2199f9f963336abf5fadf8c57667f00c1b99102556ab6300c327db7be07a0d200d30cf61b8c1693600cdaa1064efec50100d1746be531c089100cd1c5255d8cee0800cfbeba9100082fd00cb30035a0618cc100cdaf453bbac97dd00c7d812402e4021a00c9eb040a6a3a1cd00c355cda8c14d0e700c170e20b4e1b53900b9201a9d4083b7c00cb1df9ea9d0100b00cb26e11cf61d55e00cb2cba063975ba100c763fa20f58f1bf00c7a0be6c74270e600c7c35e3031315056abf66dd980b7ceb200c1bbe528187ee8100c329058ec20426100d15fe3554c331a200cdaaef7b6fad20900cfea50eb652711e00cd1ce9ce570fb5200cf27ab0d892e49700cb30b5dc20fc71100cd208f1cf4beef800c7d956d0bfdb3ed00c951569ca86ec1d00c356f7bba2d727700bff45915aedc05a00b923047caffdab0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨441,93095,0xc74dc933ef3150a00c757c7896afd0fe0000000000000000000c3ab703bfe86a8000c3f06960b3bed1e0000000000000000000bd1ea898f5dc14e00bf2681fcc14102200cf51a9eab22552200cb07ea2b240a34e00cdc48adb13a2bca00c9546c2a7c3ee6000cd0684bebbf495700c75ebcaedf2415a00c9f3fae5300320800c50f340abd2c4d300c7358f66ca8262600bfa4d4ef5e121b300bded5242efa6fae00b56ebd3c5a004690000000000000000000c74f44463d6182a00c75946bc7d17fe70000000000000000000c3ad8b101b021cd00c3f29e3a10541560000000000000000000bd1fbcc251c39e400bf27c4f9567e9af00cdbaca9d3e7770800cb090392c31c15800cd2aa19e1bd887900c955d948097b1fa00cb5c1e1e727dc3d00c7603eb1e8d44c900c94e5618660286a00c51056b8ea442a000c5a4316b23e7a8900bfa6501c7b4ab2000bd50b1827cac3b900b569b4ced43df21⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨449,94448,0xc38c52fe4e2fde7000000000000000000000000000000000000c113fdc49faf0dd000000000000000000000000000000000000b9debd50c3b983f00cb9078ec2a0381600c73721cac74395c00cb08f920ea36b0400c58c9351ef58e3000c930aa46b98803700c3958d83ea8c3e100c7229fe899763e000c1379f9d373564e00c36fa8fcc505a3c00bbb4f5b272de1c800bb2be2453f5c59e00b19d58c957d62c2000000000000000000000000000000000000c395c1a9d6e1cd0000000000000000000000000000000000000c11c0edf946d580000000000000000000000000000000000000b9fd6daf8741df800cdcd55ccce4619b00c73dd847f9d11a800cd313e3d92cf10000c59531abf3c083a00cb5ef7a7892a57300c39f03cc21930ce00c94ecb060b08de700c13fc7c41fc1d8500c5a789436f5707200bbc538895e6b55500bd5975a095857af00b19c7c98490be39⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1013,94978,0xcb0c10c0f0ce82400c377725fbb64d6500c960b1274b29f4c00c1dc78409e1ac5600c79245ea5108cd000bfe44833396f0f500c57933756b0e8f800bd68298b585eab000c1c5d69926e9ff300b7b156a0c1cb5e400b96cc5f4a6fff3f00adc3b837231e9f3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨579,101170,0xbd289a65cb0938800bd327ef0a631c0500bd38fe3dcfc967100b95782501b9e79800b98f8f2d26e770000b9af7ef687fab7a6ab1a56f0fbef55f000b3b4300794a99fc00b52074e66f1e1c000c5a0a7c2137f5f300c11ae6e43397e0100c500f1257e6a19d00bf4f87735de598000c3119434d7eac3d00bd3d6b70045d10500bfdb2eb3bfcca9900b9c3c306279d37e00bd0357da85840de00b54b84ef94fd36e00b3d6f7d9b46ff5400ab45d3f5eadd9a2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,102302,0xb95dac15ab6ef8800b9684e1b25a24e70000000000000000000b5adc278cc7714400b5eeb04c8151fb40000000000000000000af3d975c4f0338c00b1257499946b6ee00c1eec60decafcfd00bd49bf8cd9488bc00c12e523da78086100bb8426b0d91c95c00bf41448183e902200b96fb703afc700800bd1cb51db7ba6fc00b70cf8e3ccbd50300b9544d8f983b95c00b19df4f412c0da300b128ae25f06368500a77eea7e6e2b8fe⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,102445,0xb5aa9ac42006303000000000000000000000000000000000000b31d117739e7cca000000000000000000000000000000000000ad004c504715f2100bf248f4d56641d300b982eada9b9c1c900bd65c44df1a8d2600b7c88f51b11632f00bb7e76aea2e2e1100b5b456628e52b2300b95711f1fbe0d1600b33f4ec67977e0e00b5a0486dc71b59c00adb62a82b0cbae500ad5748fa7d62d1400a3979f6eb707ffb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,102605,0xbb5f74e03ae616900b5cc8a60b4fad6500b9acd96e5ac5fa600b50f0630d65c87400b7c82278ae16ab700b300d32bb09b7e300b591e510d15fba000af66852cfbed26500b1cce2eca47bc3c00a997d2a959a719a00a96d3dc34c1c806009f7d143cef18063⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,103687,0xaf12d4a8224047b00af1beb30a13d87200af21e330bef271700ab37cff4bd6fce900ab6a8262774e93800ab876550f250a886aa359280e9be5ab700a57edb67a26854000a5fd19fceca88c200b7a8991dd13376200b3120febfc2316f00b5ff31b524660e800b13d78ce2536f4300b50a095b7a6ffa400af25f434f6a8d2600b1c44248458edd500ab99b9dfe5a565800ade34b368cfd94500a7252e9d6bf678900a59948f85ffc2d2009d09cb29d2a07cc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,104579,0xab44add6f78932300ab4e8060e90324d0000000000000000000a786b8896b5cbb500a7c189a61bdd8b50000000000000000000a116eecb275aafd00a3036da42d6ea9a00b3f4701e909e82f00af3f760613de7da00b32b3613804467500ad7002daa060ce800b1373bab87512dc00ab55587af6b164700af0df6ce40ef1fe00a7e8b7fe44b112e00ab3b65c8782553200a36ebbcea1d982000a30bb2a304833ce00994cfb23d5a39fb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨323,104652,0xa78ca84e63bd772000000000000000000000000000000000000a5038a9d43a879d0000000000000000000000000000000000009dc9862e48435b500b127fd68747652700ab77483201b498400af625d8feda4d0900a9b18a6f8df3e8d00ad72e2388841c9f00a795acb354f94bd00ab45a399fbfbf1500a5229804ee201c700a782907bc084a8e009f8667272be1548009f402fb473f67df00956cf9fb4b92060⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104771,0xad636c6edd698b200a7beef7bd5b4a2500aba8c2b410e76bf00a7019a83a44836a00a9ba84249b1c63e00a3de41bfd52a93800a77df8af3afb3b700a14741bb2cc2d2f00a3ad965aec53691009b6f28531d2c214009b5653aa11e4df200913ead178153574⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105486,0xa102fe6395ddef200a10b183f489581b00a110803c640c2ac009d276223a0b4d4e009d54046ff637120009d6d3ff5b7e298e00954183b488499f30097744c727ad90910097de48d82f704ef00a9a6e850ace022000a50929a7c01cc7e00a7f495dc0a9fd2c00a32dfb41b2236fd00a70089202bb3e1000a11414c1ae4ef4c00a3ae026ac035d51009d7d1b74a639f4d009fc8b7a6adc1ba1009910c0b8ac21ce400975fae21181877b008dce4379b65cf29⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105803,0x9d33b275de6afa5009d3ca03671b3bd7000000000000000000099766ef6615fb4f0099ab602f3f3676300000000000000000009304b071e64eda900950110b126c8b7500a5e9ee0fd8ea1b800a132cc38d681a2a00a521b7217e6d2cc009f5da9a1f136ab400a32ad451b8108a5009d42c13a002254200a101a029eaea0ce0099ce136929e99ff009d2daa72e8b285c0095605cefb20845b0093d88fdf228fa7e008b29ecbecc31494⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105254,0x996df7d32d0514e00000000000000000000000000000000000095dd3fdf4089ca50000000000000000000000000000000000008f6465710b9446000a3171672cd9f1a7009d5dbf23cec89cd00a14bd5cdff241b4009b915bef67e3da5009f5972e6cb11d700099761d53659199e009d2ddb5af4cba8d00970ae79fc3b98590099641971b6d7bc900915d133503ece96008f8365da6af6f0a0081e0ae8fbb2d0d3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105067,0x9f37e01e1cf9e73009986ace2bf463e9009d72b628caf7fe50097bfb2bf8a846ad009b7f50c606a2c9e00959b43dd5f2c6260099462c8e00fb448009311039749943df00955c796dcce0758008bb64dadcb01af10087575cba2d0442c007b1c9f26c0df345⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106256,0x917cc1555ec5b3b00918fc530fbf733600919a89636506fb7008d5f6480c6816bd008dbc69858656df0008dea351df9f10f1008318b7649b7a01800874d9eb961ac87d0087c7cd31f5eedaf009b564da19172e220095aabe0c046e2ad00998fe1ad5fcb17c0093de32c0037e8b900978e7a1b3e7a31c0091a1df67a92c00400953af53e30ed84b008f0391c28dddc9d009117a31f6acfb3f0089080469cf73f0d007f08ea2e1948c8b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108140,0x8d7dc12e6e8643c008d8ee8e9d01856e000000000000000000089616ebb87d025c0089bd4857e09e25400000000000000000007da6e51bcd22eba00835804bee8899480097644f302157f5e0091b8e8b443ef3250095985e37fea6b8b008fe3c0b72acd34c00938ddc74e0f0c2c008d9a4c2270ca47400913738bf26527a40089f5eea242b2285008d2a5da335d84e1008510733c6b0cfb10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109363,0x8981df648257a280000000000000000000000000000000000008584e02fa8a08d500000000000000000000000000000000000079b41379159659200936540c57141c66008db7f5249bebe61009194fa0f2a45139008bdd4c94b73d118008f8651e9784cb2700898f7a75ea0c946008d2fb2bc6309ce20085da14782c043610089271761202fdec007f9b4429e7c074a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110285,0x8f5df49d13b0b660089ad6b1ab4c44b7008d88b56b56e1aec0087cc55498bb94e1008b73e9407aedcd2008576edf75c9097600891625b9662986300818c0efc7e749320083deb6f9de955b7007704a8d2923b04f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4395901600169198360041280503231272804594659402771006769917120629

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
