import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,66,31⟩
def factors := Factors.ofNum 4265 5142 4425

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d342fc2fd453a9c00d342fc2fd453a9c00d342fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨48,65538,0xd5d37f0c07181f800d5d43d6f7b843910000000000000000000d72e9370373879300d731277c3c2f3250000000000000000000d750d33431d8b1500d764a309ae9ef4600d910473d76f8ffa00d50897338190d9a00d96b6eed0b9b91c00d56150e22567bc000d9e49db56acc83700d5d4bf2558ba5c400db424b5a340410b00d732ca53d1cd06700dba4f6074392a3600d770c30adab884800dbc2f07d3f335cf00d30660f48aa94560000000000000000000d720b61e94b466f00d7212d9fa1d80150000000000000000000d77570771fd528a00d778ad11b6906350000000000000000000d79e2a79d219a4f00d7b70982739d09600d574eac879b49a900d54702071eec46400d5f1b889f51d0d200d5b48fb4e92379c00d74bb2c8714f40a00d7217f0a7921ec800d7b89ab33e29d7500d77abadf1a0365700d91dda3ecea9afd00d7c6422fec59a0c00d91ec203b4a595500d31a6837ebfaedd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨60,65538,0xd736dff7580feff000000000000000000000000000000000000d7177d508b559f0000000000000000000000000000000000000d51820e96bcb9d200db33e1ed4cd2e7d00d71b0e3654f81f200db4eec7d65e43a800d731f68ec70019900db5e80e983b03ea00d737d51c5d94c7200db54d8fcc7d77ae00d71bccf067ba18600db0e99a37ca084500d5430d6d9ff9ba700d73d211917fa8d800cf7f5a0f7a794d9000000000000000000000000000000000000d77fed6f1177ec7000000000000000000000000000000000000d758b8dc280c353000000000000000000000000000000000000d555e6f6d030b1200d7aabd96374f57700d75dd8260adc55200d7d0d638688f6a200d77a12c44b180cc00d7e732756da13cc00d781212e6b4590300d7dadef102baca000d75e22517758d7000d778489f0bb2f0000d58bc9a1473215200d3a3dc138bbd61000cfc94bb5d8c726e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨169,68838,0xd7c6a8bed190a5e00d762697b2eb7b6300d7a7a55b0f8c7f200d74482df36266ff00d7709b3bc5ca42b00d70bc2c7f2a251600d71fa4c7763f9a400d574d58531da6c300d55a947a687d62900d3361530976e84a00d116e5c3f178a0900cb90ef048165924⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨346,75796,0xd5058210be3bb8000d50a3edd96ebcd000d50d5b65e6e2bf300d30e69f9774da7b00d328c644f2fbf4400d337cb5b0d973ca00cbf9eedfb567b8700cf2f56a14dea85000cf8f53a3b6ed9c500db0fd5d26815fb100d5cc44bcd65eb2200d9c7315c36b28b800d579b4e6193bc2c00d95d58b6d05f87900d50f7a11fe9f17600d7d5b90f261fd0c00d341534f415c7d800d5d2bdbee8cb2ab00cfca128699bacbb00cfb4ecfd4af70b200c7245e97c8c94f500d503b5137f9a07c00d50871e0584a1cc00d50b8e68a8410f000d30c06d8b39b3bc00d32663242f4988500d335683a49e4d0b00cbe73d202dfafb100cf2aaa316c0f55a00cf8aa733d5126d000d77ee9eb18cb90400d5c9710455b794900d741cc9ff7ce8c300d5775a85638360a00d5ef618ae5c9a0b00d50dad14bffd67200d54e866d47e8d7400d33ef02e7daa11a00d34d817038f474000cfc56616b7df9c500cd23ac1c3f3ce9e00c7143c7d5cb351e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨503,80754,0xd1c577a9dc1f9c600d1cd5274bd5b2bc0000000000000000000cfb252f7580b61e00cfd996772f72b7a0000000000000000000c99a6e0c024793200cb9a606d339dd1500d9172a0c2564a7700d3cdb695e03f48c00d7b5cc750be3bdd00d361bdbc2eaacf200d737ad00b08da2500d1d2c0b4e93d43700d581a29d4974c2c00cff3781a21158a000d35853761fba20900cd1fee163898b4900cb9c3cd638feab800c36d9171c77bba10000000000000000000d1be576d55f536500d1c6278f2b0401e0000000000000000000cfa903a00bfadf800cfd0162150d60400000000000000000000c9778465e2c0b3200cb877b14443ffea00d58af5709d7a9fd00d3c7b1e6693e33300d536ffe621eea2300d35ce413f6fb04200d3bc1991daa887400d1cb8e8c0ec082000d31403b6334a56600cfe9d8ad316430300cfeedcadeb61c0500cd160aa4bf69ba700c91e6f94a8a517b00c32c66eaba8d4a2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨483,84297,0xcf61aad5ecdedf5000000000000000000000000000000000000cd42d35b37d81b2000000000000000000000000000000000000c76550dfc8b26a000d5e93b0246dbcdd00d18e15c20938beb00d56eb24a534ac6200d1229d65ef96b0a00d3ed9f04331313c00cf66ccb1f977b5b00d31c1fc7cb6026600cd5bf7cf674ebb500cfc50804f84e3e700c939bd6f6d8831500c9017d376c4bade00bf7fd06990406d5000000000000000000000000000000000000cf578cba7606826000000000000000000000000000000000000cd36002217fbf5a000000000000000000000000000000000000c73a1c260b340de00d35b18dc45001a600d1854057bebde8200d305619d97512e300d11b97d6e567f2800d16102d425d44e700cf5c9e19aac1d7a00cf989eca0eee21600cd4ed660046c67900cd47abc689af2aa00c921adf7c4152aa00c568293ca49778600bf310333a9845dd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,87371,0xd10faab847a8fb300cf27df5b96bcdab00cf89fa5df01b06700cd9c61180dd5c2800cdf98b366c3bd0700cbd9901574c31bb00cd1035017d5274a00c99514886ebfcd900c981ded6cf94f1100c3fccb443d523c000c1a58af2e73f48a00bb064e5c0bf2123⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨288,90444,0xc9136a268ad7faa00c91bcb1d02d5c5200c9214bdd0fa190100c564cf82874b6fa00c59e1768e0a456b00c5bebab321606b982bda955de1bf0cb000bfe7852be045bae00c14282afc7b11bf00d10256a4d00be7b00cb98a5be78b4d5900cf64fef42c4134000cb1068aee84671800cdad2d09469551e00c9250ba2b634aed00cba3d662a98a57b00c5d370aaccbeb9900c7f84636399e43500c172b4d611742a100bfd2815d302a11400b78a35de9a6c53a00c91418d3bdec40400c91c79ca35ea0aa00c921fa8a42b5d5a00c5661192d2c066a00c59f59792c194dc00c5bffcc36cd562a82bdb0eabf0fb337f00bfea082c4c840c700c143c42ffdd044b00cf4af187094688800cb99814712cce7b00cdcc21c135a22c500cb10fcf0c6a85c900cd15fe4a2eee3a900c925ba4fe948f4500cb12b1821eb8f8300c5d4b2bb1833b0b00c7516c18bcac7bf00c173f656479352c00bf35137db11bba700b78e09fb4248f00⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨378,92756,0xc54ffcf8fe5bb2f00c5598db3907b6dd0000000000000000000c1c6d65271dac2b00c304d3a62c12aed0000000000000000000bb758c50848798300bd56f3b0ad7e72200cd49cb49ae7ea4e00c9022b28a2941af00cbbcaa03df010a700c74f9ac35e39bb000cb052f4a79d77db00c56035ed2a1149d00c7fdb5915e1758200c31b1374f8d9cd800c54d0fb389913e000bdddc14ef54669800bd52efca62ed49b00b5130c497da435f0000000000000000000c558a88f37e172200c5623d53defabff0000000000000000000c1d639be436825e00c30c92450a859c70000000000000000000bb8b67efe03cb4000bd679651fa416c400cf73e76ea6f670600c90807b793a45c500cdf570f93d8a7c900c7574878457472700cd2688c44c4631a00c568e84dfbead3b00cb1f65582ee579a00c322da450cc67f800c77796a4c631f9a00bdeea08b56f50bf00bf7e36c88a6ef6100b50e64208114342⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨804,93615,0xc1a26b9a010254a000000000000000000000000000000000000bf34166bb3122be000000000000000000000000000000000000b9414629a1fe21000c9948abb1af622c00c53b79040ca66ad00c90ebdee8bacc0b00c3979690aa6995600c73d26caed4ef4100c1ab837735d5ec900c537a073606781600bf57a477c7e0e1400c1a043e8910a3c100bb0a58e52dc957d00b9a822a1c95c43b00b121c81f964b0d2000000000000000000000000000000000000c1b8eede33fc0dc000000000000000000000000000000000000bf4a24093857f8b000000000000000000000000000000000000b97348c4c20963300cbc83231def770c00c549bd3ecd96c3200cb314fcef1225f800c3aad5c86d6d5fd00c965a5aef67bf8e00c1c22b4e536eacd00c75f6ac01bc6b8c00bf6e1f8ec053bb700c3d56a94530f3aa00bb279a0223c776700bbde4a8dd1c23bc00b17a63ed7121079⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨892,93842,0xc9151185e7296d500c19acafe53048db00c771ea6db19562a00c109f718eacc68c00c5af7190ba23b2e00bf1839e4e9594ad00c3a280392f91fd000bbbdc667bbc5ebc00c10be9b6b473f3200b743b68578be6a500b9037d8fa603b4700ad9e8122f25c322⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,99021,0xbb6d6b9728e618200bb789d788e5571300bb7ff7b300ef9d900b7d17d44e7c7f2d00b90aeab4fd8e66c00b91e633d433929c00b154d8cd22f726700b3541c11b62e42b00b3bc73ab4bf9ed600c3d467e7263109500bf41116b926442700c32845b46acf1f100bd87f7044c397bc00c147712b334977800bb84fa0c7c89b9700bf2ccec2c16715700b92abe3ea99bdff00bb6db89018d37dd00b3fc4f63fe8646000b391a9d4149a46e00ab3451cd65c493f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨325,99945,0xb7d2900a3897d0000b7df489f5163fc30000000000000000000b53ae83faf3731300b5645ca38dda95b0000000000000000000af0cf7abcc5552700afe0ed2845cd4f500c12bb1629cef39200bb94039327d0fb500bf7853cde784c8a00b9ea6fdb5fead2300bd9fc5ae6788f8100b7e8234e5a55f4a00bb852841d9a6f1f00b57feb7c4c4018b00b7fc0e02c58d4ef00b14b622c017527000b10bc0e663fee4200a77ec6d809660c4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨378,100062,0xb5322c958649b38000000000000000000000000000000000000b1baab718a6dc75000000000000000000000000000000000000abcb69e8b00f25300bd7fd3e9d0bc20300b900918e32f2b0700bbe22e35fe255e800b73802cd9ac896700bb0b79498cafd6400b538604af67d9ca00b7f7fd1c8c7d73200b1e873cee82546100b548ef09d4b3f3d00ad76a1e4f9e9c4800ad4f64486f7423200a3b27c28e4cfd81⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100378,0xb9f247588ff5e5a00b5499f90bfc321d00b937a651d8d0f2900b38ed7afde79e2600b756e4ff7ffa53700b18a64afa6ab52600b53c131b70f7c3b00af25fd385e035e200b184ec785db7a7800a97d0840306583200a9828d03b19055d009fbaca352a9f960⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,101615,0xadc582ffd5cbca900add377bdd88841100addca2376c0d67d00ab144b60eac5b8500ab3dddc8672fd0400ab558dadf84941782a36dfc242a8834e00a57a742eb41d00d00a5f067b22b7b22d00b7439a85d0d523300b1a552edda9cd8900b58eb416b2ddd2700aff4dfd0be0f15200b3ac956487e0baf00ade2e0daa85a85c00b17cf292d00ac5900ab64959c6aad4de00adb816f299ad5ce00a71c4bcd002bc7700a5c82ce76edce11009d4721042b06fa0⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,102625,0xab1d7e34d82f07700ab256613cf8885c0000000000000000000a7710fb0eb8d80700a7a2f18b05a540c0000000000000000000a1322226117078c00a30e878d5d9817600b39876eab11f04700af06c46e9746ba100b1f3234cd87a24200ad3628c6853ae9e00b10b97dfbfd2c6500ab2ae6d8189d90d00ade3e2c64bde6fc00a7c41edcb97898900ab2e720c4625ff500a374bdc46fb666900a33a6b5c28c16740099ac457f8e34e12⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨355,102801,0xa772810fec13b4e000000000000000000000000000000000000a5027165f79c2360000000000000000000000000000000000009f0850bbfd6db0800b1023fe38123baf00ab49ae85db442d800af3b974b6f3131b00a985bb21ff41d7000ad53e5eb99f531d00a77a247eae644f000ab363180c467ddc00a51dbcb1881cb4f00a7877f772ac0915009fa9b34a635a4b9009f8d0542c66c5d80095f0092abba512d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨425,103032,0xad4b4d278e0b49200a7a2f466d27d8ba00ab93adb7a407ca000a5ed99b01f46c2c00a9b0407eee11e4700a3daa971720917400a783ba6ac36acd200a15838a670c96d900a3d19547424909a009bba41535ff6aec009bd1984272a516a0093042667c8e7287⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,104094,0xa1115f5a432b3a500a119c54b1fd85f300a11f495028d1a8e009d47b0f9d6ca319009d785dc892b5c22009d9419c819217048295b8740cba0c38c0097be7cd267215cb009923b205fc2f39200a9ab1901f99ac0500a50a2f7880d474600a900e7c9f16dcf800a334f9a2d1ca2f400a70dbafacd0204000a1230b500ade3b700a3d5373ed7350e2009da5b32f94a11d900a10b2976e3dfac600994d969eba6f06800991b451696c3394008f898787c116cdd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,104875,0x9d5a9cf995fc491009d6423835e8ef05000000000000000000099bac0c57c23bbb0099f57e7c66979da0000000000000000000937506727c4eccb009543fa0deb1e6e700a70cfd98165ccde00a14beb3e2ebafb300a541d1985a96703009f7fad846bd43e800a352343b36a4ed2009d6ac4e0f674cbd00a12c691b9432086009b0e46c68f306de009d73045a834cec80095bb4ae6f456c3e00958aca7f6bad0c0008d051d8f96244dd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨329,104845,0x99c5f41e464bb9b00000000000000000000000000000000000097395c534ce8bda00000000000000000000000000000000000091451ef09936f1e00a3552e606bf1b00009da24dddc6dbdbe00a1990ccbb876570009be55404afc4f0a009fb0d0e641f64860099cf32c99698cec009d84f1c0bf0ee25009759b596deda1ff0099e5f04c08409c6009301b05b38beed40091f9a6059c1edf100893327e8c0e88b2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104929,0x9fb850cb91c144b009b0bb34bd3c3361009f078fe04f553ac00993604f2763f5ea009d15b68f0c91ed4009725c97f9a51a3d0099eb87db9f300d10093a6153698884a600972509f81aa2550008f11ccd5bbe1567008f2bee96961dc2300852fab9a4c39426⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105574,0x935994ffdf4db4e00936388e3984f20c00936a2d38f1530cb008fa42c554fee075008fddbd859f84158008ffe48c260e0d1700891630155178381008b28d8b64beaa49008b77e22312f782b009d19e201f05eebc009755eab30998a69009b4e981983f966c009587c415807cf5a00995ba604d212c8500936e933c8881aaa00972c45e7621705b0091095e44b8ccc7c009357b284e5684cc008baa03180111e53008b558cb9120e7de0081cac712886f4db⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105788,0x8fa7bbfecb39a2f008fb3510147db8de00000000000000000008d0c4ffa056d3a6008d2ff2d6e3b9485000000000000000000085616aae4046739008773314a43c526a009954fcfaabb6f1a00939c940a66c1461009793e0e2eabc8fc0091d8477528e1cfb0095a4cca0103b8c8008fbb407d127e687009372a2722162f87008d4743f02e4cc26008fc3e91f2ec145a00890266fc31abe2a00873ccf79ed4f57c0079ed5dbfff2a6af⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105607,0x8bfb415499480de000000000000000000000000000000000000894d4b2021bdd64000000000000000000000000000000000000818b4a05604029200958e3215a792bec008fe190b1135a6710093d884bf10f84aa008f145012ba441180091ed40c20a02179008d0317eaf2d6f69008fb1970a32312f30089742518c3e8f99008bfe365191430440083c7abd79a2e29a007f6ebfa7bcb39f400736702f084bd013⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106048,0x91ce20430e6fbb4008d16ef017f1bd4000911001da1dbf5c9008b3cae22e506baa008f167c17a3d2b3400892011b9d51f422008bd225f7d370579008574b53ddbaa6310087da9f5779004fc007dd1c4f6a03d80500775b5d28bd769e600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108119,0x8506282b538de6d00851379d8019435a00851b04699d24732007fbd3b8cecbf07900811e1c1261ad94900813d5e5de3d9f2800751fc315c904ee400795fe3c7698377b0079e1ba4ab5b0da7008f01f4937b05f42008934e33912d6a4f008d27b17e127c01e00875344dc83f1038008b1fb970f3731aa00852027dceab43ac0087b549de00baf910081511dd4c96dc1200835c7cb5bf39c94007b173e58001b6480000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110923,0x7ffa461c7bb595c00810908e1ec8bb2d00000000000000000007ba4597c689cccb007d0f6dade0c4c9400000000000000000006fb18257e3a684600756adb941af4091008b0ad3c6c2b643d00853c102014a9cd70089295ce9dd88640008350671cf861640008717606e002bfb5008110ee295d2591a00839e16861d4fb84007d352f8bd203e77007f65eee412dcaea00771ff27bff16d6f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112878,0x7bea5eefb49370400000000000000000000000000000000000077bdcfef39254920000000000000000000000000000000000006bbf056689a6442008704da0d0327302008132ad86c0962f500851da9efef0099d007f407b91121c0790083078813d6fa8e5007bfcd45d6836c8d007f82bdc342057c5007916611ea80d372007b58ad8156153df0071b1c9bfe4d6cc60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114186,0x81ecde06f904f25007d2049142b526c000810a6cf711005cc007b28e8b1fe0a169007de232f7503900f0077ca38212493c5f007b550072c4d7e560073be1c47ed9488d007712ed8a3d40b6e00690b33a47fd52a00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 329997087973942570248209761835940994026912532242716978742548484

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
