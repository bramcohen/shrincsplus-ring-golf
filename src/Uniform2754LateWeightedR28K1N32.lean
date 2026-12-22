import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,28⟩
def factors := Factors.ofNum 5351 10066 6042

private def p28 : Recipe := ⟨0,65537,0xd18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨512,65538,0xd7c5c1b3e997ed600d7c727aef36e60700d7c812cb7a3286a00d7f9fedc5d295ed00d90295f4e5e58c600d905c50d0c0cd9500d7286c117dd823900d782939e3090a3300d7b38211cd41c8a00db2b911b470c4a500d720f70cf7edf0a00db80946174bca7200d771874f524903000dbe1d8910be3dc000d7c8b2f9846c7c000dd20ca02e3868ac00d907ca47d56ca2100dd3559e2db3a63a00d7d1745cb790d3900dba2cf74c43cbae00cfd3b78742e877c00d7c75f303cb805200d7c8c52b468e78300d7c9b047cd529e600d7fbfc641d40b0000d90394b8c5f135000d906c3d0ec1881e00d72aac720143a6e00d784d3feb3fc26900d7b5c27250ad4bf00d992469e0f02a2a00d721e93e64dd1a400db02706091ef2d000d772c80236e877500db442448f208edf00d7ca5075d78c93c00db84e78b589aed600d908c90bb5784ac00db9e57ca3f6ae1300d7d3b4bd3afc57100db03775c21cf6b400cff515f67487cd9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨673,65538,0xd7b497952c86f4200d7b759482483b540000000000000000000d74d0d10b2da5ad00d7590e6ade578590000000000000000000d33331145d9092300d3e33813d9e2c9800dd01d85a932e68c00d7d277b24f6665700dd0828251378e7a00d7d8e873396019a00dbffded9c2a2ec400d7b93b9195391e700dbc0addb92f924c00d760c6deb5091b400db2caa3b132089500d531a674737c73000d5069aaec004c4100cbc31c8300e90af0000000000000000000d7b81a2538eb51300d7bade3c25d8a4a0000000000000000000d750229284f984c00d75c2e230b2c1aa0000000000000000000d339eb0f2293d5b00d3eaa3974d79ac000db5f00d1f45573a00d7d5ca1cf9d303700db685c4db52f7ef00d7dc6f08cb6dbdb00db5df13f7ae2ed000d7bcc226829a99c00db33bcc1081e0ea00d763ed11db98d3600d99c3cd6bf7c5fc00d5359289a9a53b100d356a0f09948b7d00cb7f428c74cdbe3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨375,72109,0xd5e84b0a3c2e60f000000000000000000000000000000000000d51df39cffb1ed5000000000000000000000000000000000000cfb5adbfef5fed500dbb3e308d07cb2700d7781e0745a20f200db7fc120711bf5d00d744e10a7bc270a00db35df3df5be75000d5ec47a5fc5437c00d9b21b345af43eb00d52abb9fb78cd8c00d7ae1b2d718a93100d15b18e9e4b34ec00d109430153f517e00c7429b779b48f16000000000000000000000000000000000000d5ee341086e1828000000000000000000000000000000000000d5214a28cc7dab3000000000000000000000000000000000000cfb35f8bf982bf300db2b7933f02275f00d77c697cb13fae100db089e308dc60df00d748b29a8b967d800d9acca0c1f7a5e400d5f23839e2f028700d92ddc7b252bc1900d52e29eb1a3ced500d72bef12816f2be00d15af84527e520500cf61db25a55f40e00c72e385546f6f6a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨480,79464,0xd94b9a41922278300d5945f1cbc9fd1e00d9084600979df7a00d53871e82de3eb300d779c68eb04409b00d3982d6b17be24f00d5c92264a3223cb00d1974bd7391914000d36f4f7fe861fc500cd391396df1850e00cb2a81f32f92c4900c1ef01124ba1505⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨535,85248,0xd10531ce38cf2f400d10c6a9c523c8cc00d11128da592c66800cd70dcc7f67214000cdaa74e6d915c5200cdcb45e68a002f53ec5552f69d4a3e5000c9025443b4ad8b400c9633e84aece65d00d79b1e8ca00fca100d34d0d19cf292eb00d72e027acd5b32a00d1d9ed4972b74c700d58600f449bfa8c00d114641baa2adb700d39cf9ae52ea85a00cde018df85853f400d10feb390491cb700c99e8e99a1112ca00c76aea24bc154d500bf0f852e1cbaa7600d105e062a9c7d5c00d10d1930c33533300d111d76eca250cf00cd724416e9da6e700cdabdc35cc7e1f800cdccad357d6889c3ec55f7003dc3c0a900c903f954319d59900c964e3952bbe34300d71dc024e8b330900d34dc42604b87cc00d5a630faae42e7c00d1dafac300d578a00d511ea757a7c2cf00d11512b01b2381f00d324b3d301f435500cde1802e78ed99a00cf88d311a20584500c9a033aa1e00fb000c7018ab804b653700bf1223d4bbb45c0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨624,89418,0xcd47c4a893aa92900cd509039473f4a60000000000000000000c9cb59d6fc6fee100cb07abd6a6cd52d0000000000000000000c1f725b0ae94f8e00c53aab92a4d39e000d52242580acfb4a00cfcd6daca0152db00d3962a58c598dab00cf37f0258f1c85200d1f1791cc2f0b2900cd56ad29a50df7000cff9e4496b642d300cb1e4c92f76b65400cd54820523f132e00c5d8b6ed8f0c50700c3a1dc7a6b8b69d00bb32040a80c42720000000000000000000cd497fc268f3a1b00cd524f5c9ef071e0000000000000000000c9ce714c4dd787300cb0945f8781d4b90000000000000000000c301ddcb6a4bca100c53dbe3a10fbb2500d394da344b3342b00cfcf8609a5f388600d31cef34a2a309100cf396907672928500d15e7c3048d7e2a00cd586f0d1c3e34600cf67116e2b7f57800cb1fefd885d3b9b00cbe8f622c1da74500c5dc18f4d4e640700c32c28f18b5509800bb337e5c9ef69ad⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨663,91739,0xc992a8733302ed4000000000000000000000000000000000000c724769d489477a000000000000000000000000000000000000bf90ecc1789abcd00d1745dd82c4dcb300cd24e82cff3a4c000cffc09b64f8662400cb81dbde0a3830600cf2edecea3ad49d00c99b50d6c51d53700cd2c07fd8bc8bef00c7488e0e3117b2900c985703f3e1896300c1b5497e7b0d99400bfd049a6f5ade7a00b71a00dae18f1ee000000000000000000000000000000000000c995dd9ad4aa0cd000000000000000000000000000000000000c7273809af64c43000000000000000000000000000000000000bf9a2cce68e464500d10428cc90be5c300cd26fce2ac982f700cf6510439c48bd300cb84b27c3107cdd00cdab721d8b0c46e00c99e8e9417206c300cbaa67123d24ec800c74b6df396a654e00c917b8c5b07477500c1ba6c1f9f3f59c00bf4f48ff2bd9d5a00b71c79953f9d192⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨722,93298,0xcd3cb10054204d700c96523376aa0f7900cbaaa4fa35cda9000c7ccc7d73d396f600c9f1264429af1c800c5d9f9e937458ec00c7d9b9a3f2e86d900c35ac7eb4f0af2700c517c0ccd7f408200bd3a982033fcaa000bb3eb459c1c85ef00b199c17a1463e12⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,95189,0xc1d460c7c67812400c1e52673621ed8500c1f02a691c54d9c00bf01fc8ce0635b000bf33060457cf81800bf4ef6cf9e2900a3eb5938e8fe51d58800b90eb23072961af00b97014b79f5534c00cb08de13a599aa300c59a5f79e2677f600c959ee22a7b03fb00c501013e212405700c781a1b8a48d71300c1f7aba15f7b6b100c5551e63a29ce3700bf60b1b7b5d98f300c15615b399e3f0a00b9abae686d0d9ad00b7841dd6510d61100af0bc703a16055b00c1dc868ab3f5f4700c1ed4c364f9cba900c1f8502c09d2bbf00bf08ce6cca15e3900bf39d7e441820a300bf55c8af87db8953eb5d5bc2fb162a6000b9194f8176df6be00b97ab208a39e85b00cd47c954b0603ae00c5a00c088da729f00cbac1b044325cdf00c504ade8cbfc50000c9dd3cf351244ab00c1ffd1644cf94d300c7a626abadadc8200bf6783979f8c17d00c3a758bb53e266200b9b64bb97156ebb00b9e0502cca2e5eb00af20b85ba5ca246⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨841,96837,0xbdf16e3be56a69c00bf0154815179ed20000000000000000000bb1ba9777d3893900bb510e654cb54fc0000000000000000000b3269db8c551f7b00b551f66e3f647e200c720dac44db9c3a00c1bc52ebd162dc700c572f491ae2d90b00c11177b0fd4559a00c39734a2a45ce4300bf0756f9a4925ca00c169dadaaa8e62c00bb74bc464baaef600bd9285f465a221c00b5f2de4b27ef48500b3c24c546f2542300ab3bd084e14baf50000000000000000000bf0212ff6938c3900bf0ac8809d85fe50000000000000000000bb2b8f9ca3e87be00bb6180822895ed30000000000000000000b386ab1b68d853000b57314d83f03a6200c96578bc0f7074600c1c97b147f1126600c7cb134a895dc3800c11a10f9d25400e00c5f7efd3870835100bf10db6721ba65d00c3bfd027bc3255900bb858734abde34000bff224668406b5500b70afe791b78e5800b716a20b1ee626000ab84f4cf554c40e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨958,97435,0xbb0f437c43b47c4000000000000000000000000000000000000b7551d052cc9840000000000000000000000000000000000000afcf8083bfe5a6300c332e90b97b5df500bdd6dd2f8b7e99c00c1886006e593f8100bd20d173b50ff9b00bfaea673ded841b00bb169ab0f452f6600bd82bb5385673a500b789e0e5d34726700b9bde32b01475b000b1daa188df9d37b00aff75fc3227458900a72d8fd920cdc02000000000000000000000000000000000000bb202889200c35c000000000000000000000000000000000000b77332d891f6824000000000000000000000000000000000000b134fc8620cdf2300c57bd107a8afc3800bdeddb1f68126cf00c3e5955688fd2e500bd3008e42ad2ce500c30a79af229c00500bb27af118073a5d00bfde99734c87cfd00b7a92a4659ca81f00bd13e758d4428f400b3100cd24d4546400b33779995689cdf00a790fae5077e9ec⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1165,97572,0xc1916946f85c74f00bb0add4e2dcc77a00c1002d6faba9b6300b948df18347944600bf181c0bb76c9c200b73f445e96e053900bbefe4d59d39dc400b3ba9dba59b768000b90f3ee48775d0e00adddbbe442b1e6000af27de9ea5718b100a36272eb016d241⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨676,118983,0xb5366478d24e9fc00b542fcaab75145e00b54b4239d15bb8c00b11b40ad8c3b78f00b150a96c2de100400b16f17f748285443ea797fb122fabced00ab09d14dfebfb6700ab6a6a9ac946f5700bf77b9fef0baf3d00b9b40ec0b72080600bd890fb446f343f00b7b3f2bf2c21b9400bb5c50c4a96d02900b550e4e7947788800b7f0a2bda1bec0100b1826790bec3e7800b3aafb15002815a00aba589245bb962800a9ae8587ca9196d009fa9c951e657eb5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,115968,0xb13cefe405c8c8a00b148eb670a0de740000000000000000000ad376307bec0f0600ad71b92795b88d00000000000000000000a515f829bb98f4400a741804c92626a000bb6202c4baa382600b598e6b063f8f2900b97bf835adf138400b3a42db2c58b45900b75c3369e95d36600b1514b46459360b00b505d406cb1880c00ad98b2e6afa038100affac7088f0e99b00a7e099b1f671e9300a5d1120722e2345009bd7cb9707d6e8c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,114096,0xad554a552194193000000000000000000000000000000000000a973ee763a0a583000000000000000000000000000000000000a1a2bef7148e0a600b75f1e25d56e57d00b1959c6269a9db200b57faecacd83c2c00afa9531f1668a8600b36847f8b9dadb000ad5f0b2aa11332d00b116d3201e10f4600a9ada7c2d32db1e00ad16e2ecb2b182500a3b9807dc35a8c100a1f9e474bd4b61f0097b1a7f13d53436⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,113217,0xb36b9cc32298e1a00ada24770dcee6b100b1901481feaae0800abb98ebb1aa8d2900af793164f88e8f700a96c6d264b25e2300ad202cdcb1eb49000a5a588b849f537600a90e29bfb73fe6b009f38d8e75f87b99009dd9e3cbd20601a00933d40eb89f937a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,113917,0xa5524a2fa785d3200a55f2f76836798700a567a7a5a95e0f300a132c42bed583e700a16e5fb367adf2600a190565f5327c473e977c4fb940a2c67009b0981cd766daa5009b6a59e3cf3458300af7e9a5e5b8e0d900a9b36613d0971b400ada0c1b4ab5adef00a7c58360ffe440000ab8097cb12812c500a56d6cd104440d600a918d78f4ece19d00a1a5e3b2fc11dde00a3d269ca90136e6009ba59eda880259800999e7dbc5246557008fa2d64245587b1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨252,114879,0xa15c9545d2cefa300a16953578ed1d6300000000000000000009d4a98386934178009d8af36f5a51f9c00000000000000000009519b1091052a1d00974649f5c791d8700ab8ae5ca6ef7dc700a5bc8c4d1edbd7400a9ab0e075b33de700a3cc143158eb72f00a78933b59c58bdb00a172390e3faefe500a524c453d4e2d19009db5f941666405f00a10fe0687c3d6290097e59b35f40dd7a0095ee1a77a743d7a008be5067aadc8dd1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨277,115067,0x9d74f6ae0065ccc0000000000000000000000000000000000009987bfb1b8fcc7000000000000000000000000000000000000091b1a025e9b602b00a7977819289506800a1c79f1ab6ed4b200a5b8c5891f2568e009fd8782b22e241600a3983a3a34aea51009d7f846fbf9690e00a134d02656d9f3c0099c6c5920ff8a96009d2a44c01d21ec40093c4983a61ca9b40093114dba8c4baba0087c5ab90633c6bd⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115138,0xa3a97c6c4b908c4009dd8808413ca0d300a1cbdeb0b757b78009be98a203b8a910009fa8cd1151b38c900998b10a541acc66009d3cc7885fcbde90095bbfcd1315f196009921c60fd7cbc52008f46ac8333173b7008df04b82981b0aa0083447174795dd80⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115860,0x95712d16a9a701d00957e8f516971c820095877dcfb33aad400915145e8d46886100918dd3e8d455c430091b00f82ac291c40087c6f0624251f33008b2df37aa50befd008b8c4031f799fb4009fb9c3076edc6b40099e94c359b8fe0a009dd8f35731edc820097f4a2ade07df4b009bad257d3b3ccf400958d67ffb24e853009934408a0992d8b0091c59301ef1c1ae0093fe4ee807e0bdb008bc80f555b3044f0089ad1542e8fd871007fc42f9e7c10475⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116255,0x91743d399adeecb009181ad707bbfce500000000000000000008d5f8b82fb8e543008da287e4fd64f26000000000000000000083d85c1035d53fc00874f3894ce92a5a009bb7c8b88cc34f80095e5a0ed5e2ab5b0099d564a5a2471a80093eff32ed554abd0097ab040222d7ae900918aef0bfb2094200953a44d49f1ffb2008dce90f142b7b90009120cacacba43f60087f37ee43e0b63300853be84983ce47d00759a670f619f3e5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116009,0x8d7c58a51661137000000000000000000000000000000000000898363460e8775d0000000000000000000000000000000000007fe9007c70331ca0097aee9f37f167550091dbab9818dfe330095cd598c3933814008fe7fa73703665b0093a68eeecd99991008d8742fd18f2e3700913ace8425ee6e70089c517fd7b88e72008d2581851d3702e00838bfb4bbe9d19b007b56e9f9921b0b6006d509edec0b0133⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115962,0x93a79ec74a2aaa7008dd3af22baf08840091c4f9e1e47331c008bde9434fce2693008f9bcb86273f360008979e2d4944c224008d29ca6944414f700858ec00619aa60b0087f0a9496aa1018007d1ced19ae46f4d00715bb203abcab3d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117338,0x852dba92df0ed3100853f3358e0ed47f00854917d8954b962007fa24367fddbf3d0081150fbb4305b88008136812b23f707d0073601111a37e7a40077ae864ff022806007926b03a462a7e2008f99552f30da11b0089c19dfdb5f5b64008dade5f2955c64a0087c149c957767cd008b776382967104200854fd5707a4e6840087f1d37d347084100814ba1df3a338b0008339af2d0ec13a0007955a50255874f20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119517,0x81079ef914c6f0400811620b7488361e00000000000000000007b5a246f95e8907007bd85a6210aa5cf00000000000000000006f093109288a86c0073bbf18e3a64b42008b775010431eef3008598f6386d38dfe00898234eaa646d1800838f54c48bbd26500874893ed0a70b4400811fbc3c777528c0083ac97a90c1f539007d1309b8b910089007f281ea27cdba590075604b0f6a8c1f70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121163,0x7bd0f083b4a9b4a000000000000000000000000000000000000774fcf0710c86780000000000000000000000000000000000006b11750d81a55ea00874a4d536313ed6008165c30df3a497d00854f2bda1ecf947007f5823a29de9e4d008318cd883da71ce007be5d83084240ee007f6b933ffc323860077bd848b888a3f2007b0afa01ad1e6ca0071095cb7a09e1220000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122387,0x831aafdb26a84c1007d30d4c7f0484d900811ba20f7ef6b8f007b2172d481e252c007dd34241471d93300778def4c2a5ee4f007b25598d71e675a0073411ab738af0210075985540fbbca33006746e96ef5a757e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 51536656912741069188115107302477859578162955618828225693447150

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
