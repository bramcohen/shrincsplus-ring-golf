import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,55,27⟩
def factors := Factors.ofNum 4294 5322 4478

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34e4a9da399cda00d34e4a9da399cda00d34e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨64,65538,0xd5ccda56584453200d5cd98b9ccb06cc0000000000000000000d729e8a595f0de800d72c7cb19ae797a0000000000000000000d749a19ff8e9daf00d75d717575b01e000d90c825ca19c29200d504f086082dea400d96662892b1592b00d55c6bb5704da2200d9ddc4f27cc9dd700d5ce1a6fa9e68fe00db3d7e176da516800d72e1f8930856bb00db9d9746428190d00d7699176a1c9ae200dbb52c2816d431900d1a06c50501df200000000000000000000d7275b5096f42d500d727d7009386a7b0000000000000000000d77d9658db339ca00d780eff4f926aee0000000000000000000d7a4d62fee9c9e100d7be941ab1dbb8e00d57ca0c5318401600d54eac34343d91300d5fbfcf51e1f69d00d5bec3dcef5606e00d7527515079740500d7282b4509cce3600d7c138c62a9045000d783102a55ece0a00d922a2bbfd1730700d7ce553037c86fd00d91f0a08ffc9c5500d1cc0834529ab3c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨82,65538,0xd72b1ee25ad29b5000000000000000000000000000000000000d709eeee99e0d55000000000000000000000000000000000000d3f44abded9f6a800db2a5cb28c80a4a00d71235cb10e6aa800db43f22c8e5035d00d727c12010c9de600db51c87827ab15d00d72c10adf44d14d00db45f1e3ebd131700d70e2f5c5993ce000d9f9bf88e3c560200d524644f6fcafbb00d5e36ad0575319d00cf0921e4549fb56000000000000000000000000000000000000d77f5c993800592000000000000000000000000000000000000d7546c31503d538000000000000000000000000000000000000d53d06543fba38a00d7ac0e00a2a8af100d75fb42fe63bc5200d7d166a81c00a5b00d77b3f81964564f00d7e60e4658cb48400d78096c4624b1b400d7d63091315f9d400d759f267e9713e000d76c33ba1e7a35d00d573ea5b72ebb4c00d34ad1af935077f00cf4818ab969a5a8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨200,69159,0xd7bd442f81d0c2100d75ae5dba51e9b700d79c3f0796907bf00d73b432cbb5f35200d762dd896c8f46b00d70092eae8c460b00d70f899416a759700d55b2ce58737b8e00d5388dcc2d861b800d308060f79e255800cf86ed2e05dd6be00c9f079d0a600592⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨326,76500,0xd3d95ff3fe120ed00d3e274366e56c0500d3e86ab844b176f00d1d1e8ef7aa853500d301805729e4e6e00d30f7cce31c136d00cb61ef041d8a0bc00cdde233c0e66f5f00cf40cc99604430800db0044e47fc443200d5b071d1927ae7b00d9a8377febb570b00d55e46369dd52d000d93fed4216ad13200d3ec7ab80ac255700d7a23d70665fbca00d3185cd7124bf1d00d58981cd22e793700cf72d1a35cf861700cf17b84cd2e5ad800c57b62ca6b4ee7f00d3d6c9939ec46df00d3dfddd60f091f600d3e5d457e563d5f00d1ce937aaa2707800d1ffab39834881e00d30dd213c98090e00cb55a945bc2f9a600cdd8005cddb9bd300cf3dbb29c7ed94300d775dd3047b662e00d5ae5c96731603d00d736ae7e5abc8ec00d55c8e897ed2d1900d5d620a91d9701900d3e9e457ab74b4700d534df371e1dbe600d316b21caa0b4be00d3241628bf45e6400cf6fc033c4a1c5100cb85317bc58a59800c56a6f726ad54be⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨455,81716,0xd1846e257cec02600d18ba2abc0652110000000000000000000cf62e0dc02bc80c00cf85edc24da687c0000000000000000000c917f14eab15ccc00cb34bdb1f655a8900d7f53801f0266d700d39c9b184faebae00d78388f0f3c146600d3373457b9e509800d70e7c8d87b675700d1909ecbb1c52a400d5456f5929db5c000cf9d11ef30419c700d315ae8d3ce634b00cbbe05a92c747d200cb0d9161799303900c1c9d329094a88a0000000000000000000d17f99b98e563a300d186c69731085940000000000000000000cf5ccdcdb59834000cf7fb87dfc5f03a0000000000000000000c902d7cb8a5f5df00cb293f02edfc03e00d56f475231d0db400d3985f2285b1ef300d51d3e8f69711c100d333d70a9484a3700d38f6fae37240ec00d18bbd7f5f24cc900d1e30365ab3c30600cf96c6f559163a000cf9e340d5c508e200cbb1f2ea57bcf2400c78aa4bffe7d7aa00c1851f5e3bc4967⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨469,85304,0xcf20ab4e345d31d000000000000000000000000000000000000cbf9678f7e81109000000000000000000000000000000000000c5da9494be20e7d00d5a1a231c7a2e1f00d152357f8f9d05300d534b29153c06ff00cfe64210c8633db00d397b90c10d971300cf2528fc36c3f7e00d1c9538febf6dea00cd124fb60e5a69f00cf5d249a292b36600c7c6184e9b7526900c743a7c7d47565000bdc69f3a12d0702000000000000000000000000000000000000cf1a324cd594596000000000000000000000000000000000000cbe99ada98ea49a000000000000000000000000000000000000c5a8e332627815100d332effe4e71ce600d14c510edacafca00d1c7fb0fda86e5700cfdd0b3e44e378f00d12e2ae95f839db00cf1ea4b80684fbb00cf54e9afc1ed8fa00cd0a35858490df700cd060af90c2ff3000c7aa3189749e46700c3de3bdad38a30c00bd76b18c568803f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨468,88338,0xcfca2139386d34c00cde341dbfd4ae6100cf47d37716749b500cd4c13e7102e98000cd9cd4d90cf929f00cb74e9efe3441ef00cbb095bd7ac0d1300c932f38ed3ca84600c9230e6dda4f41400c35080fd6a93eea00c1019fa1283b08f00b920e77a915ab9e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨322,91453,0xc79c0f531d2a0da00c7a9417ce312d3600c7b1ec2b35d93ef00c3f6ee43a2d044d00c526dec5198c28b00c53f9a07910de056cbbf4a6c5980d9a600bf35209cefa402d00bf9d4b6797eb2a000cf95aac59df51f700cb3f6281c779e4700cf14a1f57fb6ccb00c9a37a9a9c076f100cd461978949437000c7b7d3bdc36104f00cb35365304897ac00c54f4b9eb15434200c759fa0567849ae00bfdd0bb3fcd385500bf062ea2810c3d700b59972db5fc688400c79d128b6829dc900c7aa44b52e12a2500c7b2ef6380d90de00c3f8bc599e7a25400c527c5d0176118f00c54081128ee2d096cbbfea07624b681a00bf36bf63e721c4d00bf9eea2e8f68ebf00cf091d21a13a4a300cb400a37ba3e1dc00cd6be365d40afb500c9a45a9bb023c8d00cbaf48a54433ea200c7b8d6f60e60d3f00c99d73a454113ad00c55032a9af2924600c5db1812e5e901200bfdeaa7af45147300bd636e37bab73fe00b59dad09fa82e5f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨387,93914,0xc3dcc5e04124ca200c3eb55fe7678f1e0000000000000000000c12de01d615f21a00c15efd65bfef0440000000000000000000b9aa57b25ae6f4000bb9f28dcdc620a300cbeea75e33f9d5d00c78138034e40ec000cb4888e2f77cb6f00c5ec3eee87ac35100c97955b984ff4c900c3f57a82dad463e00c763b6d0e36c8b500c17fbf2d73a298400c3b41b78f84c9b800bd277b2bd57f2a300bb6ed05d5eaa9f100b311e7fbb9d4f8f0000000000000000000c3e7ca3d715845c00c3f6605a3a5a1ba0000000000000000000c1375bfe57e4c4f00c1688bcc8e2dbd20000000000000000000b9c8760f9252c2f00bbb2606a640d02700cf1c57653e9094b00c788e3a37649fba00cd79b3df6f2691000c5f62eea07b6adc00cbb1ce5dd8b6c1c00c500447a0ef69af00c998f31d0675b9d00c189595542bb0a400c5f55fd582f592700bd313e0ad1cd43900bda5b5ec57e587f00b3126a175bb9747⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94936,0xc1198742299712f000000000000000000000000000000000000bd85f06c9995286000000000000000000000000000000000000b76027f3148862700c92091f4c659c0400c3bf6d9ed5f563900c77be3eb52fe11300c31b99ec4d729c700c5b2488cb320de800c1202d36fa7290200c39c0a91541e0e800bdb88ee37892ec400c103b5f925364af00b9361ea738b456500b7ad24a77f6359500af15d905906d74b000000000000000000000000000000000000c126f6793bc186c000000000000000000000000000000000000bd9f35b0900bb21000000000000000000000000000000000000b797706b5f72f5300cb4bc1ccb8490f000c3d12af83034e2900c9b4be777ad9b7000c32762abf0afa6200c7f3470841afb9a00c12db3d6750412400c5d9b4e63404ce000bdd25cf779d485100c32a9424fe97fb100b95586b56dcfdc300b9ed5e33d0a3e7900af68026c3007519⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨929,95249,0xc77e288bf30d08100c111d451b8cc6f300c5f56a49489dd5600bf5b7cf564272f100c51d28169b65bca00bd620f5cc31571f00c30ae33a3c90c3200bb0a38c8f383bbd00bf41b88964954a200b5559f01ceebbe500b5fd384020b2eae00ab68bc42fdbb49e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨519,101056,0xb9b7d0b28b5b95700b9c6400b8ac120100b9cfbb0b318c70e00b704a9c19a2514500b72e093a379d9c300b7459c1a69ce6896caf4cf87009ceaac00b155e95e0e6b92700b1c4c65b0e2a69f00c331f8abe343e9e00bd9eaacc8b62c5600c17a2773974288400bbed3e14c93297d00bf94aa01b21e27f00b9d6308aa918bb600bd635525845179b00b754919e72a848500b98f4b41654f8d100b3044fe0dc0345a00b177ab386c9d5cb00a902991bcc24611⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,101953,0xb707cd3b99e609400b70fa3f2d6c0bda0000000000000000000b34ba9343d4d87d00b37c2844915391e0000000000000000000abf3f01594e54cb00adcd03a52dc147800bf6edc0b129d81f00b9e93043049cfb700bdc254eb394708c00b9217c27a8af88d00bbe23593b7da4b800b7151a0de4d059600b9b0a46a9d336cd00b39c7295a2887e700b70820cc8c9020600af4546a946616bc00add5c16e35406e200a533c76db0f0250⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,101994,0xb346c3d143daefe000000000000000000000000000000000000afbc09ad9d6805a000000000000000000000000000000000000a9957a9078572b900bbb887502ef3f3600b7238625733eccc00bb0ec50b02df75200b55a15107c6737600b923b173da9cdcf00b34e08f2f17f0f500b70861eec37857100afefba7689e809f00b3455decce328ca00ab595bdc614390000ab1201d4c7ab31000a1483222929f3df⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨443,102187,0xb90cba21437eaca00b360574bac65aa400b7496a52e61870200b1a0da1492fef3a00b560934c7a81f9c00af8e20c2f8a60c800b33911cb25e3d2e00ad18e60a224f90300af6a75de13d45c200a743c71b04e4e0700a725e051a9a4c36009d34e42ce77c6c8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,103359,0xabae6f4ee7d32ea00abbc85e1d7998e200abc5c693aab7c5400a7ec5d03a55371400a91de7089a0a33600a93488ebd7cf1fd6ca115da8a8a8f80e00a3318a7ea07ec8900a395c4c8fbce73700b548f5841347d9200afa8be50bec65fb00b38d7465bd6711900adedfa2d5b9459a00b19fac00cbb0de900abcc145a449a1a200af636b63153c27b00a942e583bd9df1500ab7ef6e70c2c0d300a3d31bdf554591600a34b72d75fe54ea0099b1fbd7eb403c0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,104339,0xa9001ee8b7d51d800a907c8ecff618690000000000000000000a536768a6c8029c00a564b241b59af6200000000000000000009dc3ad4f6371424009fa0332163ab83200b187bf466b546ca00abf417f67e4a0e800afd5a819de31d9700ab20e14721e7a6400adea3f003a3843800a90d1fd5bdaaf6900abab207f68e48da00a5837d708e4040d00a7f65a60a01f4ad00a12570d5895426d009fb4a966197ece100971184c977998e5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,104474,0xa53adc3f5cae420000000000000000000000000000000000000a19e9552a0fc7990000000000000000000000000000000000009b73abea2378b5c00add33c143a4924b00a9281ca640d17c500ad183c8cd57fb9c00a756d5fefd37ab500ab261c5030e439700a541f0a4bc3c3ef00a9032cb1d6e018c00a1cf9217e9f9cac00a535723fe78afb1009d3a831ae511d19009d0546462f3067b00932ca8d06d3bb86⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104634,0xab1a91cf63f6e2300a563222604cca6200a9523829f77c7a800a39a1e945c6413700a7612ff501566be00a17de812bd11a5600a531e61eda2e888009f06bb2087bc5ab00a15a2230cedff2200992b26bc8b033a500991a11ddccab6e3008f09108fc7c5eb2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105365,0x9da0773bf140d09009dad6758822cb9f009db609aeb838ad00099de32a190ebc99009b12eeab940d962009b27308ea408215009308ca28039d0a8009530c0f7fdadaf30095871bcee49b49300a7526b6fa4279c500a1a81fd064853ec00a591280940f16d4009fe3d8b7a97edc200a39c21e89b92785009dbbc16fcd99f0a00a15ab73e1fc4bc1009b33eba2901c0ec009d732631cac3fa00095bde0f8313e5a000952428ffec32b13008b817e840adb8dc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105681,0x99f1ff890498048009b0029233092860000000000000000000097311baa26a70b500975bc2c7128156a00000000000000000008fafb2ff6671b260091a6c04a5d2840100a38a918f3229993009dedde810be2cf200a1d35452d8d8eb6009d19ed7dbb0d8eb009fe32f5f04f47be009b05136cdf63396009da2189457b6d7e009777b67dd622e9f0099eccc4c1a2916a00932126662f8b94500918a2b9fd0710430087f2b0c5da35456⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105132,0x9729ca9a25c6f9900000000000000000000000000000000000093869e2d0a62d1c0000000000000000000000000000000000008d282cb6960abd1009fc4384271a51ae009b1b2fe38c36b7c009f0d3b09ab8e95c009945880cb124032009d18e9d375c31bb0097305bb1180b9680099ec8e14f60addd0093b459bbeaaef0d00972419a2e471097008f1fdc4282b0052008d4538b79fb8df6007f9c29cc226edf1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104956,0x9bfbf7c7683438600973df3cf7747560009b2e499a823040d00956cea7d61ad32d009939315461708af0093501f89caf3beb00970b48ce9e30b43008fc05596a3dcf9a00931ef5af371c10e00896cca4e43db10b008526810fcccc5850077efbe99ef434d8⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106162,0x8f3898768dfd1a5008f4822eb332f59d008f50ef8882916a6008b21f84352c3e25008b6e58ba07e14e6008b93f2c56ac65ec007fd40bcfbc4db4c008515c306bf9399a00857b7367fef0c97009918117e37b66b300935ce867330a6c800974788d4baaaeba0091877e2338de4aa009546f737f43b4d7008f56ee6b47831e0009303270bae52498008babb40ad5d179d008dceec91a6c12d20085b791951030908007bce0dd2722488b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108061,0x8b3a8c9f0d99468008b489b59a722f1000000000000000000008724cda1bf80b3c008770573d191839000000000000000000007b608d5ca11c43200811e6b58181c875009524ba1e3b29c56008f69f34c9e0c89100934fcd1f2a8e666008d8d915e44cbfed009147ac6f32537fd008b51f057dff5bc7008f00f419934c61300879eee6524d26050089ef11015c67f920081c59fee19a29c90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109296,0x873eef504238e850000000000000000000000000000000000008342dd517093b79000000000000000000000000000000000000776b8a72756415f00912696b3d56d19f008b6a7d79d1da6a4008f4e341006c5c2a008989a4d17800020008d428db025da43300874a1d5100aa9870089f6ffbe5a68b3e0083890cb1c0a88f80085ea65b98484522007d56685fe42b4800000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110232,0x8d2189700fde18a008762f8ccf66fe1d008b451c570e789b600857cd4002aab3bb0089343bcb958445d008336ada894346dd0085cdc8dc6ce65a7007f49289b72c7f3a00818e27779e4e9690073b29acd0aa0e9d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1896339419427019079751753855432435112375945046138315133308469268

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
