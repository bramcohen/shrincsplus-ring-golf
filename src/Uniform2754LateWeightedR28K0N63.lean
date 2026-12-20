import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,63,28⟩
def factors := Factors.ofNum 4272 5185 4438

private def p28 : Recipe := ⟨0,65537,0xcf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨41,65538,0xd714c01cba7ed1900d715788216aafae00d715f19d3805f2000d75385df28d5b6d00d7594799ceb240600d75c8f4fc13476b00d72d6157c25aa6100d75bd1a0692f07200d77506018d2920000d9506a9fadd446a00d546148c6d854f700d9bb33423aeb37800d5ad2e1a3452ff300db2188683849b2400d716441f71a155400db74c0c5e8eead800d75ea4296fc064500dbcbbc5e9018cb600d78472ea7e25b0a00dbb7e7eea98a57200d19a6ed7f1a94a300d7119bab49054e300d7125410a53177a00d712cd2bc68c6eb00d74f6796185bf7300d7552950be3880b00d7587106b0bab6f00d7281622786d0fc00d756866b1f4170e00d76fbacc433b89c00d5d0e160a10beef00d5428976dab693e00d73248b60328dab00d5a8714d4ee9aff00d7902e118bcb77100d7131fae0027d1f00d9016914a1a36cd00d75a85e05f46a4a00d93b6c46f13dd9100d77f27b534381a600d9199527cc1da8d00d165b9eb75252dd⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨65,65538,0xd750bd3397f2b2a00d75268608b204e80000000000000000000d71dbbeaa53db8d00d7257fc01e2b1c10000000000000000000d39366cd6e56c4300d50defc8c34fc3300db5ffdb419bb18d00d742023e309818500db78215d4b954a600d7558d01d90615100db810429588a74000d7538c2e57a59f700db6bd45e8d72c3a00d72a7aa93c5e8c600db1418f950fa54800d53cf064294cbb200d7074370ef590b500cf4e0673bc308960000000000000000000d747591219d238a00d748ff987a8ec4f0000000000000000000d71330c7459031e00d71adf7b4cc27350000000000000000000d364e041ffd658600d3ebb798bea7ce800d7ec76a960c5c9200d73a85095a262be00d9078594a3bd73600d74d21029ddc59700d90e35f395ee1e700d74a203b261df7d00d90000a131ceef200d71fccfbc74927c00d78408c904aae2600d5245cabc0cdffc00d36253fc35d4ba800cd59e4aeaf62743⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨49,69969,0xd5c58dd12efc48d000000000000000000000000000000000000d52b2d177c73ab8000000000000000000000000000000000000d17a6c73379a04400db66592bda451b700d738d80be56623f00db4848a6ca7b5d300d71a2a134b601c700db17decca87f1b400d5c889bd24b8c5300d9a91b331ee0eb900d5353b4fae4804000d7ee67f066498d800d1ed6f5ae18ed0000d385dde95ebf51c00cb3a9538028d9f7000000000000000000000000000000000000d5a7e4e3a50aadc000000000000000000000000000000000000d50dd9cb66763a5000000000000000000000000000000000000d1195c809e93b2a00d7fa189e12fc94c00d72ab472d52fda900d7d10b43d10c67200d70b89020c2123b00d78d9165d68a4cb00d5aaccf2e895b8f00d72f15d9b2876e100d5179bc58a1257f00d5607d9792d174100d187114c692121500d10843ca77f340800c95f9cf6ba45483⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨179,77361,0xd74703e7ed12ba400d5645fbff269cee00d7105bf184ccae600d51ce37fafab64d00d59f5578607de1f00d38896fe660609900d516268bcbb5ac500d1ad84f5ff7cbb100d3121347686658200cdbd1484c94fa4f00cd1b647ea06f2d600c56cd695a9674aa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨374,82860,0xd12040e0554358f00d1273314244aaed00d12bc2f37de363200cdd6a1598b2142e00cf09aef943afc3800cf1afca9bfbe2bd00c7482c354a174d900c9a1efdd17e9f5a00cb15db7aa0f4c0000d792cfc8d5816b300d349d0650bb114900d731fc30d875c8c00d1e7666d372d37f00d59f29b457661f800d12ede9d6533c6500d3db70e777b02d900cf25f795cb0788800d171bd2084fc77000cb400494a7298b700c9d77e36f08678800c1766c0922a3d2300d11e560acd3bd3200d125483e9c4329200d129d81df5dbdd500cdd2613ffa73c6b00cf078eec7b5905600cf18dc9cf7676dc00c73be1798b3441500c99bca7f38786f900cb12c8cbb13bfd100d51fd9c7e514e2900d347e8fc914a6fc00d3b77aa712ecab700d1e48b9a9179b6000d32b55efe322ca600d12cf3c7dd2c40800d159360c979332800cf23d78902b0ca700cf0f6723f76ab7600cb3cf1e5b770c8700c74672d8667d92d00c168ba6fd2a000f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨431,86626,0xcd9e04756e7de9d00cda755471f125da0000000000000000000cb50217f5b17d1100cb77411015507c50000000000000000000c517839b4c1751600c71c4edbf1fa2f600d540fc95a0b43e400d10251eef800cd700d3d26b73443e18b00cf6c8283112072700d32dd1da2834f4500cdadcbd1bdd3d4600d14ccb23a15a46f00cb91317f9b0dc2200cf013e183ee766800c7916d19276835e00c712ed60be87a4b00bdd0ce449adf4930000000000000000000cd97c0caae9df0a00cda10642a4ab5470000000000000000000cb48f096bb6b9d700cb6fe48992b70a30000000000000000000c500ef4f917abe400c71012663fdcb0d00d1cc2e40847371a00cffe4ccb32e390200d1500ecc3f6b13d00cf67c98c54d1eb500cfb47346821a1ab00cda775119c2449600cde409e9412c05600cb89b94b9fd7b9800cb78c3e6963443f00c7849c57760e6f200c38a156cb26d14e00bd88528da0ba9a6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,88780,0xcb1feeadddd0fae000000000000000000000000000000000000c7dbbac484b9798000000000000000000000000000000000000c1e69649dc06c6700d1d334a4f48188a00cd74712be1d333d00d14b688627ce64100cd00531425309d000cfa185d23e97aa600cb250b45d73fafe00cdbe56c6f6e608600c90475866fc42d300cb479f71c01b8ea00c3b0bb8599cedc900c352c8b4e87c9fe00b9f0bc949a4243b000000000000000000000000000000000000cb182bc4d670f65000000000000000000000000000000000000c7c9b6c6c6d7d4b000000000000000000000000000000000000c1afa2b858326f200cf4f771323664a800cd6cb40f8bd63c900cdde68a2fbd5f0e00cbf50b784370b9800cd2e65815ea79b800cb1d3979ae6189a00cb452901f94e63800c7f66a1766c6cb300c7e0d3244994d2400c3920f862a45dd900bfe0bc58784134000b98fa0354f8c38e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨437,90463,0xcbce7661c5985b100c9ec9a2635ee6be00cb4362465f529f700c94a4d043aae7d700c98d77868f442ac00c7690c4d28bcf8f00c7987a5e95fa68100c523ba67227a2d900c51392dd85d66f800bf5c37ae940d47a00bd182f150a6e5e100b553c89f39730c3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92490,0xc390f889c08c1e400c39dbf36190244400c3a6234bc2fe52000bff5c22e1cb063f00c12421a55c49c9500c13ba2e8171f4a57cb91b29e705ceab600bb4a7a45f21f52700bbb64554ca3b42f00cb92bb1c0e221fa00c73b9f231dabfe700cb0fda2f4489fa500c59a7464c6cc96800c93df10223304ec00c3abdac5886447400c72def7b33f686200c14a8d3e944e94600c35ec7d395e558a00bbf83dbc821ba9600bb31bf2526b6afe00b1f82d8d0069b1e00c39915d055d57d200c3a5dc7cae4ba3200c3ae40925847b0e00c10222092d5d66700c12b62977b4efdf00c142e3da36247ed7cb945501230aff0a00bb5865c7f32de0600bbc430d6cb49d0d00cda38b4bc9f92c500c740fd5017d740d00cd1b339b1db67d000c5a1884bb4fb61f00cb4b3701ea0862f00c3b3f80c1dada6200c93a8a6aa8b1e0d00c151ce30b353c8f00c56d6ccb3b375bc00bd03149f41951ba00bd3e82d003c470500b31047013c78952⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94089,0xbfdc42cd5c9643100bfea68446ab3bb80000000000000000000bd39ad3cd8757eb00bd694ee0dc0f4880000000000000000000b5dcf25d774424500b7cb99e48b856d900c7e8bf8bc124e8f00c37c578c379e7ea00c7449c837a8906300c1e69a5e8e17d7200c5769a43509dd2500bff44252824fcb300c36666cee90514a00bd890b8e0ba0dd600bfc8d6ef1b0ade300b941c285144b09d00b7a5f5fa07a046400af44be5ba9676cb0000000000000000000bff14fa3f07dd8400bfffa5246d6f3ed0000000000000000000bd4d6ecac0af69400bd7da54e0f0235d0000000000000000000b720c2553ec4b7900b7fda7907f2922d00c9fd270ae6c523700c389fc90dc9d1ff00c95229cc37b69e800c1f8eeff579333100c7863dd4000b69000c104cff656d588400c5755d39ac5f7b000bd9dc0734dbce3b00c1dbe968367be2700b95c193b761691f00b9b793aee7d1c7300af996a8b60a0bcc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨708,94519,0xbd22956d34d03ff000000000000000000000000000000000000b9a2ad337e38ec0000000000000000000000000000000000000b399308c16d82a400c521c6fc14aa0b300bfc225306cfedd600c37febb392d8e5f00bf1f99a99117c4100c1bc12108cfbe6400bd29252ab193fd100bfade8f1cb2941400b9d4d4cbeebee0300bd193a4a26bfb2600b55fd19378c7b1400b5056498d2aa34300ab678dbe965c3fd000000000000000000000000000000000000bd381bc79c67521000000000000000000000000000000000000b9cd21b881ff3db000000000000000000000000000000000000b501ffc9764904b00c72ddffabac6e4a00bfdcb0b0c05b3f600c58ff2daa20a53c00bf31ce54d45771400c3ce9c119ddeaa900bd3edf82e2976ac00c1bfdb9b63548a300bb005abf256421000bf24f7e91f3dd3100b599d4e32624a9600b7104e3bf3f5af500abea3e144bd0827⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨801,94512,0xc365a06e6aeb08200bd22424ca9df72c00c1d9c5e02176eb600bb75918af317dbc00c111824eb57f4b500b986383dae6e51000bf05e7f162909a000b732d595b93016f00bb487800e16cfa700b1b395bfae48c9c00b32ba22b05459ce00a9050d3947a27fe⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨473,99583,0xb5f7efb7e7af7dd00b703cd180c805a900b708f213242f61c00b33bcdfec62ef7400b36b0071cd0604a00b385e4dbfc73eb87cabbd30363ab461500adc0469e0a8ec9100af26743c70347d800bf49ffab4386f8a00b9c25c554aac1b400bd9ede9f637b16600b9111320cbe513800bbc6e7054ec711e00b70c7353328c05c00b99d93e16f9f04200b396f5764ae27db00b5edf80485ffdfb00af517cf41726e4800af049833c8b133f00a58154eaf58d55e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100428,0xb33d17eab8face700b345e889d87b7dd0000000000000000000afa5030a920b33c00afddd067bbad5130000000000000000000a95b16c19d5e9e500ab397e64f56c14a00bb9efb4c5b414c100b716f8f5412ea7c00bb0324d3453d03100b550a197f377f0b00b91c3924c46d8ac00b34c0b8ac1fae9b00b7076ac3ddd347300b101cb51a7a41aa00b3526a2f466c3b100abb314ef4e6da5000ab564c242d4900e00a1e03180dd52c03⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨367,100513,0xaf9aae567f404fb000000000000000000000000000000000000ad2498727067fbe000000000000000000000000000000000000a7267c2c08eaf9b00b905ce8d180773d00b35d34d09b6696e00b7473a4d6d27afb00b1a6481af8b574000b5688b8cc9fae0100afa32dae74cfedb00b3509367962e5e200ad43b1f5d8a95bb00afb120ab6143c7900a7e519eadb7329900a7a733b3394a6dd009f0e895729cdcaf⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨438,100796,0xb54f451e8d5712300afbac27c50e8e4c00b3a1713341bfbd600af0a7c27aaec03700b1c864698f47e7a00ad05703138bcac000afa1188de1c6e1600a980fe76b62113c00abfa3f5c6da616800a3e7478ef0fd32900a3e676d87827b01009b13be4c9b7292f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,101991,0xa929b988b5b84fa00a932f9dbe17eec400a9390d4e94a111200a566ef127e8d7c400a59d5fd9fbf81a600a5bc64d69354b237c9dd903857f4c2c3009fe5d644e33714900a13e56c2ad2cb0400b1ae7e9edf917b900ad17f070d32ea6000b1081f33f47a7be00ab4b46b31a82ca200af1a54a75e10ed700a93d3105f66e6d300abf217ea4ffb2cb00a5d013e7515228100a91c36a6442878900a16c7f302dee18c00a1254bbf39e95170097a21683cbb4595⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,102922,0xa5742f5c2a314dc00a57e995fd0adb950000000000000000000a1dd705c569daa900a30f43ef6bbc2c600000000000000000009b8c8d949bf93c7009d5cedc7d4c979500af0cbb3715e278300a959bbfafb3b24900ad475b30de418c800a796a72d458b3ac00ab5d805631bc2de00a585d960090a87400a93a47f87b61ecc00a324ea5986ad15200a585fe213487378009ddfd0f4eaf81c8009d9505c294df4210095132c659642c8f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,102999,0xa1e0a47e7e715d70000000000000000000000000000000000009f4dede171401410000000000000000000000000000000000009956dd81a6ad0d000ab50abe6f94d1d700a5ae28c3b1d7b9300a99a96b880c15c800a3fb59c73acf8cb00a7b90415f52857900a1eaa4aa01b182700a5913c58382ba32009f7170a1577bcaf00a1f8d9117bdd834009b131c1d447dc9b009b007bdba6ecaac00913f5eb56eead7d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103113,0xa7ac93ed874cd1600a30f7c4427b5c7e00a704e5bcff5ba9600a13f915803cac2100a51710d9ebfac33009f32e3ae2da66e200a1f42dde51bb7e7009bbcacef1dd2bcc009f2c4e93332b00300971e9418ef6da4d00972c0b627d710c6008d37571dc527dc0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103746,0x9b5382d85a8d139009b5de85d752c925009b64d887989a2890097930bcb9a83af60097cfb1d0cb24e0a0097f1fafee6a2a9d008f6f06efd89349a009300df2caacc00700935398e6e733d4f00a50638f458d0ab0009f4ad88a536797200a33bc9b8bca456c009d80317e70e495500a14b7a69586a871009b6970c2f1d51ad009f1f4f1b94f8a77009903c38369aba45009b41e90e289701700938810c73e000720091a7a787f2bad0800856ddb534869d65⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104369,0x97835b61780465600978ef9a3c67b66e000000000000000000093d365a108638fb00950dbb4100aa5c900000000000000000008b43ae62f3dee9b008f0d1c96ef78ca400a12b687c0418626009b785e805cd1415009f66924d9e259580099b2e167e0c5edd009d772c7dea8b8a9009796f247873fac4009b4824a639a5a7500952558cfbe023c200977e914a05f04f8008f9bc57f7c6cd940089fdaa17a56cec0007dd3156b30277cd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104645,0x93ba63467f890da0000000000000000000000000000000000009111d988ab378020000000000000000000000000000000000008745acb506110ec009d521b30274fe800097a88320d2cea97009b9386da7ad9e5f0095e8a57003855e50099a3bd7b853367f0093c4cb972d42093009769b4d66dda29800913754e3f6cfa8f00938f791082b1517008b3ac9107a13c120081b11194dbc607c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105554,0x997729da179dfa40093d55606f5bf6250097ba31354fd77c2009309de63975005f0095c053767b5fe50008fd9f7aefdb0b3600936c44223bd73a8008d1f3c47427a8a0008f52c1f0239df4900837a7e431d5e0360000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108022,0x8b8d5c164d6f22b008ba3461c174fe69008bafae85d1c5b71008725a83ff5a6cb500878785b344115cb0087b7b3fbcf802130079d3ae9882fdd6a007f1df3d21d0dc8c007f8776143db340500958c6a68c17b77f008feb194bd572eaa0093c4e57cdd1f29e008f0ba089a55835b0091b0c4123933f87008bb822ddb996540008f392118dc805930087d624308dfcc3900899a58f6a580f83007fc5d65eddd53530000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111346,0x875da00015a8e7d008770505fab961a2000000000000000000081d7731d48e8d950083460043d80c5c7000000000000000000075604725d6610ee007b26dd7e34b719800918002efc9ec04d008bd59488cb23336008fa808f32bdb1ca0089ec59c17805c7d008d83314feed493f00877cb35c3d26afb008b0c7d6162be75d00837d95a9081f6d500857b6592f667593007bd3fba180439a30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114000,0x83315d4089d157a0000000000000000000000000000000000007dbeaf0b4e77939000000000000000000000000000000000000716b420b6a28c73008d5aa6e0411c5b40087a390a53f377bd008b757213ae553300085ac3516bc83ca700894b304d72ee58a00833f020de6136700085c127cedc93496007f2d301fec166c900815002298cabd98007760812c85ce3100000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115941,0x892a1a83ffffb5500836620e677a7efc00873b484ff622a6a008165ffbacac15db00851092d14d7629c007f0120ceb4b2a71008163c4858a34cc00079a58cc7c5d21cd007bfbab9f620c433006db2443ed2741e30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 19153571592126823490009143069641470329275969651538546038933640264

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
