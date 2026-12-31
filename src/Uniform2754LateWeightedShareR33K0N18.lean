import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K0N18

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,18,33⟩
def factors := Factors.ofNum 6124 12483 6847

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d5880c52d9a019e000000000000000000000000000000000000d7880c52d9a019e000000000000000000000000000000000000d9880c52d9a019e00d1ea0f67900820500d1880c52d9a019e00d3ea0f67900820500d3880c52d9a019e00d5ea0f67900820500d5880c52d9a019e00d7ea0f67900820500d7880c52d9a019e00d9ea0f67900820500d9880c52d9a019e00dbea0f67900820500d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨1402,65538,0xd7a9d0040c6d26b00d77a1c97c7fa70b00d91c2ac3d8499ce00d7f8c3e6d4781df00d97a8d985b072ef00d94e80f46efbc9000d9f5b0775bf9d1100d9b452bc8ac20ca00db428c84131810500db01eb7ee85149200db31a8ae6ff18e100d13949b633a5eae⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨773,65538,0xd98e2dba31d17fb00d9912347cea5fd800d99314d1db65e9e00d942ee3e707859800d9525af7c023e6900d95b24e5927935c00d1a70967d19398f00d58ff7aa90a060600d717d31cab4364500dd9a4d9a11957ce00d978d624e34b3dd00ddbb1c63eaa8b0900d993f0486fb849600ddc9366723f4d2900d99467ca3809c7400ddaf36cb9e96a0c00d960b89efb7cf6700dd37ce8a7f1dc4000d748b01ee9c646d00d5391a4a2f4830700cb6618b020e226600d98feca97c39c6100d992e237190e43e00d994d3c125ce30500d944a804f1bdab600d95414be416938400d95cdeac13be87800d1bc27a10a6d14d00d5953f38ded6bf400d71a76e3d25e93e00dd5941f8ce8726600d97a38c8bb3255700dd7570e04c205fe00d99588fc38fe6ee00dd820a701cd301300d99626b982720dc00dd6d381ab6d0c0b00d96272657cc248500dd081ebbed98f8700d74b53e610e176600d3f544c09f2617000cb75d3abe569c4e⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨563,70031,0xd7d8876b49b31db00d7ddb285e8226480000000000000000000d70eac63d1a4abc00d720c34b5402f9c0000000000000000000cf18ccdb5cf73f400d1c1769188469e800dd8b1474fc3221700d9587632fa36b6a00dd66628064ceb2600d932e498fca999000dd2ab4adbb3693800d7e13e49d8b8e3200dbaeea4d81ebe7400d72c8641f5024e100d9b14df6c8e6d4c00d3608351b19f2d000cfd317e87bd62f800c7465bfcc9b1d620000000000000000000d7dd4a7b9f4a98f00d7e27ac129e75950000000000000000000d7121e1b338540500d72446b8217f16b0000000000000000000cf2d61206fb969a00d1cd61016d7e16a00dd4ff307ea979c000d95b557b6d6508800dd31cee5ee93ab300d935a455b562aa000dbff8b9cf68719000d7e60a0a66da50000db72e7c1633ec4c00d73014eb81777a800d976620e9c601d300d366f7ed886467e00cf89493fbcd10e300c74c53f8a42931e⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨631,78365,0xd58934e1b90e223000000000000000000000000000000000000d3756c3bbce71ab000000000000000000000000000000000000cbac31b497f704a00dbca695bbd2842500d77fd56b7acc0be00db70688b20acfcb00d72ca1e9c73345c00db096abef840caa00d58df4975d9d0f500d94158d47c3b44d00d3902e1e09c182d00d5fb473ffbcfd9b00cf26a2dd7ba6c5900cbce50bb230d22a00c3089b40a36d21c000000000000000000000000000000000000d58fd6005385a34000000000000000000000000000000000000d37d32d377ef528000000000000000000000000000000000000cbcd8f973f5a29500db88d19e3d16dc600d785322f02d42fb00db3d300b3716fee00d731245d417c82e00d9cae7a1c47603100d594a0571ef4d5400d917a5fa0c6c37800d3982e479f9171300d5bca782d0867d000cf30dd77b17179300cb8d2c7d91b34ed00c3127c3edaf50db⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨926,84813,0xd94fedc7c887b0200d542c7f4de5345600d7f277de87a7c5300d3cdbc8c9337f5200d743e85b7d6f82d00d30cfed90ed5f5900d5571a811c778b600cfbdca71d5c2a6a00d1ae382f584c48600c951eed30ba9a9300c748d59352d1e3900bd2f09716ca1a9a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨946,90200,0xcf1769180bb7d4600cf20ede0ef451bd00cf272e4a064cea300cb2e2dd5df17cc700cb6d37755488d8000cb912274a76a2b000c134c480906d7df00c50b0672f1bb82700c573a27cbee6b3b00d7134d0e7095aa000d1b43abb4e8decb00d57b34e2a6ce1b100d120b310d7c9fc800d3bea81e8b2e61b00cf2b70a35bc162100d19a277224d11fe00cba7ed4572f4f5e00cd83de4f1d15f9300c5b3a817f61b28e00c30bc0ec6e34c4f00b9626e0836ca71c00cf196d9e8b6e1f200cf22f2676efb66900cf2932d0860334f00cb31c6cee23e87e00cb70d06e57af93800cb94bb6daa90e6722c153c6a45ada8f300c50ff5b69de5d0300c57891c06b1101500d73c6c185af675300d1b692d24427ce200d5b6d1312ae1f2800d1225dc5d35f94100d5041007ae0f3e300cf2d7529db77acc00d1e40baac866a3700cbab863e761bb1400cddd5ea677daffc00c5b8975ba24576900c3414408ecc08f900b96babc9bd61d9c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨933,94610,0xcb2024809091edf00cb2a3c369a8081b0000000000000000000c730099acc9110900c772506d3ae80d70000000000000000000bda4d312922401000c13361b9b8a6c9e00d34361f4eb7208d00cdf6723283f26a100d1a7bd62a8026d200cd3b20a2cce017a00cfd736d4f4d126700cb314549bf8043900cd9e25961a57d6500c79eae626d22d5600c9a95bf4ff5710200c1dbbf32bd513c300bf25283f267200900b5838142ef1caa20000000000000000000cb249820cc6297100cb2ebbc8a85e2a70000000000000000000c7373012f9d42d200c779c0bb1f2524e0000000000000000000bddf120a85798e500c13f6eb51b701db00d374f269d37af0a00cdfc667a25b378100d1ec3e0b2a6922500cd3f2a1775f68b300d1134ed607af29200cb35ccff13294ac00cde965cf07a055500c7a64d8aab1381100cb01c90649f568f00c1e8ba511be52e900bf5dc363632858d00b5949b5da28ecdb⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨989,97216,0xc7287a958de37fd000000000000000000000000000000000000c353997e084c9c5000000000000000000000000000000000000bb3a45c1f2b67e100cf595c8cfe4666b00cb093f0e644063a00cdb8b9c4e218e9f00c943d0faf77d89c00cbdd75f54cc7d7700c7310718a34d50400c99dbaa13b6074600c392a673061697300c5b5397b6876d7600bd95141d3bcefe800bb2ed7676ff819e00b149d873a411d43000000000000000000000000000000000000c72fdcb36bd8888000000000000000000000000000000000000c35f93534e46223000000000000000000000000000000000000bb6715e353de90400cf8f10f60bc060400cb0e6f391105e8300cf007c5e815da9100c94aad79b4ed44900cd1756eaea8f08c00c7387fe997ee2df00c9e8ba02024dce000c39f3269ff36f3100c707332e055439800bdab65ae500d4d200bb68e381be2e78c00b1632e7808f915b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1267,98626,0xcf63dd30844d7f400c7170be9c6a804800cdbf691ca99b2f100c5505aae7ea632c00cbdb960ec9c919600c337511cbb8fc9700c9900deb7b8667900bf82f81ca3140a700c58a0e47f2c41da00b912bf3c36b10d300bb0376f10bd220800abe5dc8a5a2f281⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨2051,99778,0xbf0cc2f1296007100bf17c71bd18010c00bf1f03503dcfe8000bb03f580de1e28d00bb3aadc8d0dcdc400bb59db8309aa05d00b137ced50e2becb00b3c0dfdd690372f00b5357cb3da988c600c76b085c8d1bf8e00c313c10d1200d2900c5c1f35a4c67ee600c145aad0e25204100c3d2fffccd95fb300bf23f135498698e00c178be2d112d66100bb6da46e0cac42800bd49559f7daa7df00b56989d1ae83aa900b3022c85f1d75a900a930fa7d21b335300bf0cc2f1296007100bf17c71bd18010c00bf1f03503dcfe8000bb03f580de1e28d00bb3aadc8d0dcdc400bb59db8309aa05d00b137ced50e2becb00b3c0dfdd690372f00b5357cb3da988c600c76b085c8d1bf8e00c313c10d1200d2900c5c1f35a4c67ee600c145aad0e25204100c3d2fffccd95fb300bf23f135498698e00c178be2d112d66100bb6da46e0cac42800bd49559f7daa7df00b56989d1ae83aa900b3022c85f1d75a900a930fa7d21b3353⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨805,100672,0xbb027fc0da80cb700bb0ceaada2cda470000000000000000000b702aef04072d5900b73c06d1fe54be20000000000000000000ad84ffdcac04d9f00b102ec298cf371d00c35bb4e1da3168d00bf0714e9fc02aa000c1abb34dceae1fe00bd3495ba2998bd400bfbad726d9b4f0400bb1432dde1487e800bd6d0b01f4c948900b7626b87ce3201600b967cafcafeb70900b18d30d43f51ae000af01481248333c800a5444c205ad09400000000000000000000bb027fc0da80cb700bb0ceaada2cda470000000000000000000b702aef04072d5900b73c06d1fe54be20000000000000000000ad84ffdcac04d9f00b102ec298cf371d00c35bb4e1da3168d00bf0714e9fc02aa000c1abb34dceae1fe00bd3495ba2998bd400bfbad726d9b4f0400bb1432dde1487e800bd6d0b01f4c948900b7626b87ce3201600b967cafcafeb70900b18d30d43f51ae000af01481248333c800a5444c205ad0940⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨861,100687,0xb701f131bed16a1000000000000000000000000000000000000b31f44d9dd0b757000000000000000000000000000000000000ab192166a2e8e4e00bf4acfc5304c99e00b9f4900809c135f00bd97a366dad60df00b92691d8f2c675300bba91e5db6bf86200b70a2733efe4dee00b964c0eb470422600b355993ad39846100b571122c27c9b2100ad554f2656749ce00ab06678d0f84ba600a115ecd10923667000000000000000000000000000000000000b701f131bed16a1000000000000000000000000000000000000b31f44d9dd0b757000000000000000000000000000000000000ab192166a2e8e4e00bf4acfc5304c99e00b9f4900809c135f00bd97a366dad60df00b92691d8f2c675300bba91e5db6bf86200b70a2733efe4dee00b964c0eb470422600b355993ad39846100b571122c27c9b2100ad554f2656749ce00ab06678d0f84ba600a115ecd10923667⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨935,100497,0xbb3c877c94212d600b5df57b14e9358d00b986a909d76016d00b51a7c911ddb67400b7972d32471621100b1fc0e2a2b3da6800b5512cf8c0aef5e00af322091b38953d00b149b49407f402f00a795414ec9d675000a5c2314acee49bc009b52cb62a53d9cc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨285,137225,0xb13aa3dbbb733e700b149a952cb51da500b15386ea367bfdd00aba7ef28e0790dc00ad0459930dc17ba00ad1feaf1f67c75022a1175ca1a0c41bf00a3dd0684811fa6e00a54c4b2c7dd930e00bd4b7d6d6aeaf3500b741036cde937e800bb2ac87958c5ca800b512110aef4bb8300b7bc11d3e087fc600b15a3f955d3431300b3fee3e71e8064800ad31694cb0c22f300af37830c6610c2a00a585b037b37667400a30b5bec6c538980097a3475ff522ad8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨157,132130,0xad122fa8cf906b300ad1f31531594f540000000000000000000a785a894c30662700a7e83208b29ebfc00000000000000000229d74360d6103b6d00a10edc9c450fbf600b902d0e7edbffdd00b1fa9551658059f00b5e3ddcd165a56900afc1007180517f800b376f8d6010c9eb00ad284e345aa2d0000afca7808153012b00a9152287afbdc4c00ab43742005037f200a1a5a265fa329f5009f1dd1f10fad99c0093c78780ebbb4bd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨215,129336,0xa7fb3a0cb1a5d9b000000000000000000000000000000000000a3990214fd0aa190000000000000000000000000000000000009b0b15679e69e4a00b3af22bc4dd1e4b00ada8684c11d06f500b19c3ebee43569200ab81babc2ea48fa00af4920fab31e17100a90719929dea11b00aba2253051fa3c300a3f39366b837a1100a73de2facfa3b43009d5fb3680d80853009b1fae31659fa0b008f7c97f0e0f0454⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨263,127821,0xaf7881895a6d15a00a972ad3f6c40ce900ad6c2d39c705b7c00a754fadb571521500ab25fd0407b644a00a3d4e18fff91c3100a774c76000a8399009fa374d09647bb500a3111c4748b321d00977c9d834d521160095dd57869fa516e008992c213a04fab0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨166,128027,0x9f739e4e84b46a0009f8435d2410248f009f8f1b77a77ddfb009b05b8af7d4ceef009b4109000211085009b62d4d0b6fdb2f228f568c9e319ce4f00932a4c82a94ace20093a01efb83eb6ab00ab50ac33fdd160200a5492b9cf38700900a943eba03fa5ddc00a32c3d42155cb6300a70148bf4c0f40b009f968808db9367700a33896c53d72009009b7846f26faba82009d88d38fa870e940093e83aaa9b0ec8b009149b38e6ff7b280087065b0337ac966⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨125,128426,0x9b4eb9ab0b9a22e009b5da6056d6c074000000000000000000095e53985bd628f200972f295134cf05d00000000000000000228bcfbc9811a1387008f531b2198e6c0000a729689aa07b02700a1213e8f817ea3f00a51dc44dd239c7a009f07e248eb268f400a1c88be6332c28c009b6817efd3e4a76009f1df14d73bd156009757c1e5d58ed6c00999936db1eef0890091082311d90f31e008d6d155a35caa9400831f9b986ae39f2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨177,128091,0x973b21aac6cf0c3000000000000000000000000000000000000930053ecdcc8b7d000000000000000000000000000000000000894f5e1272e59f100a308a0c5a2e9a29009d00e68b446d03e009ffee71298e8ee10099d7e175a572253009d9c9a75effe7f9009746554e7dbf3d0009b084ec57c10a4b009338243436f5e6b009593dd9acecb91c008bb949436aec64200897308cece6c85f007de4dee3ff68ab6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨211,127773,0x9ddef900e4a71220097cf8f70d45bffa009bcf7d5ae0ab0470095aadcb6e2cf669009976d5aa7898e8800932691ebf05ecd40095db9503dafdfde008f081ab277a14d800915c52fb8a717cb0085e114ec94ab1e1008537d19fe004bd9007905d1f893dfdf1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨88,128550,0x8dd77b091919db2008dec53f48af6c76008dfa051769e8e4b00894bea501c7cd180089969b755a98ba10089c12a6d1e343f7227dc22d30be05d2900817d5a7fb4cdc52008309234c6456b110099b499cefa4f07c0093a35d84411c71b0097a274e0afbc2a700917d38c818225d900954b7a81a76fb29008f01ac8f0343f76009191b792c9a0a010089dc2bfb6e2f58c008bf86403a60a16d008336b56e57d0c03007fbb242989cd2d0007561326fe2af98f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨58,129174,0x89ab7040f11b6500089be4b629284866000000000000000000085360d0c6c5c0e00085827c6678f416200000000000000000227b358eab26f86fb007db5d987192a48100958541bb089f0d0008f74515f932353a009373f70006a62f4008d51ecf5d879fa8009127c754c2fb76f0089cb7d74e7c6cd4008d711c0aa3e48770085b5b9e72333fc9008908123c64d9ed1007f52e1c396e7984007bf1a9519b6cb6e007185df3ee547282⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨116,128878,0x8594a8f229e112a0000000000000000000000000000000000008149c1729dc50a500000000000000000000000000000000000077c43d302ff95be00915c1074861c9e6008b4ccab1db7a480008f4e0e7728e809800892ffa124ad7686008d0c7e818a6dabc0085a2e274eec76cc008956ced7a8a341100819067c485e78a700850624b43d5e384007b1eb2ef295890c0077faedfbcb10f76006d4aa1b370f7f80⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,128502,0x8d3bf428ed471be00872da4d56736ce8008b301fedf62639700851465a6c129cea0087e9df8a466abf100817c63467495ad0008536184a5162f00007d55e1b74dc4c1c007fc7d6af2d9dd2b0075444480fce7b6d0073a163057ec4bea00676e30dc11a9275⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,129020,0x7d3218cc2243ec2007d3efbbcd262739007d479548cf9c9870077b618d7d399f06007909ad5af28ab33007924098cf29e656006bd5c7359fa8212006feb1abad722c9f00715328429da36c700891e0ef6931a94a008310312abf6df59008710ee10206294a007fecac58d4cd5260083af77d622b9521007d4d4737ba1f9880081054f864563fdb0079349a7696c70c3007b4aad42411e7ee00718e869dce16118006d25e0b1a662699005bc5079e19be975⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,129461,0x790f9840b86ac0800791b6e111825cc400000000000000000007386aceac1c2ea70073e7a29f973373c0000000000000000000675878be5d9e8e0006be63eaf3feed8c0083f4735e765e356007ddad0017ddef6f0081dc5d0353c51a0007bad4abb06cb4ee007f79e20f1cfa09f0079239c7fb98fdc6007bd586efb518c23007513c6f4f62686100774a9a5d6bd4329006d8c60596b9f72e0061c3b7b5e2bee0e0051a73029a250a8a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,129220,0x73f2e966bab72ad0000000000000000000000000000000000006f867a9f8385af3000000000000000000000000000000000000635279bbc685bb0007fb5cf1e3e226ef00799fb678072de70007da2131505d79550077798dd94db045c007b4dfb7746bee890075023c7dc7dcca70077a47c12727b5fc006fdfec16c52846500733330ff86775b800691a9e0716b4b490055f3055f167eaba00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,129135,0x7b80c389ca9819000756d736e86d08a000796f38378b36cd200734b625c6da031e007723ab9f2712f5c006fbf1615e4dcad9007365af0fe44b4f6006b7564f25943a68006dda2c9bddb1d91005f895ec36a0aaf50000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,130495,0x6b3d90d6cbc681b006b523cafe98cb45006b5df0f2df966e6006558130951ed42f0065d74b7ea00a37700670af6c75411a9e0055e61089eef4f23005b293126c70817e005b96d9116fdeb8000774d90cb3400bdc00713b5c913be0c3d00753927293b8e66d006f17a12286a09920071de4e1de1e60df006b65ea8a62f07f2006f0c3d10700411900671ebf8d837944b0067f66ef612f8fef005bd7ad0155c09480000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,132638,0x65f6d959aaaf79c00670b8f1f77430cc00000000000000000005fde82bf93d538b006161760218274920000000000000000000516e1fdd16527af0057327481ac768a600731452ac87b9894006d035b95b1662d8006ffd8d4801c1c2b0069c28fbcaf064d7006d7c0c4bde442aa0067163995bac27010069a2feb4665002d0061a7ba3b94125f60063a23e582cc35fe0057e6609a1229d9e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,134469,0x618f108d048e3090000000000000000000000000000000000005b8d9366439d46c0000000000000000000000000000000000004d79893eab40f2d006db912b9ddc09c100679b74a6db95782006b90a7d2f6c1e1c00655f67b1186c48f006924ec0e0d7fb820061a4d451ca4f85b00653c74ed1d8d13d005d262780086a62b005f4e8d5b9ae664c00536e5c2ba59d0710000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,136291,0x695481dee81fdac00633bb7a7e2b4d960067306c95d3925fb0061088a728e427ba0063b1c32598a971e005d2fa18e10e3bc3005fbffc96dacc8190057596a5cf79ac290059d3c8d54777d9c0049c355f40df78f70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 1288931478708141564794064393951545970051532586302148968448
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 1658507679764893629117814732091799228645595003898405098688
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 2091967029062717488043229489277997804783689407229209015579
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 2594722841508626982961735953547306050959604475586798275583
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 3172326644238771841172196618297474998161149901666908054930
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 3830482030832957976864026260013442903833438587961039371522
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 4575060972193700066917673304583524969341686805644678269162
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 5412122530499901146032679548218514244382543154307349559497
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 6347933933349867225038382546588284552807750581406783952504
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

#print axioms bound10
end Fast.ShareR33K0N18
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
