import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,32⟩
def factors := Factors.ofNum 5177 9468 5833

private def p32 : Recipe := ⟨0,65537,0xd173b259fe21d9700d1295b7b31b4adf00d373b259fe21d9700d3295b7b31b4adf00d573b259fe21d9700d5295b7b31b4adf00d773b259fe21d9700d7295b7b31b4adf00d973b259fe21d9700d9295b7b31b4adf00db73b259fe21d9700d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨468,65538,0xd7ad662d4a7120900d7aeb6e4020ed6e00d7af9408dc2b96d00d7e2387a4c7ac7b00d7ecbb8fa176ffd00d7f2b8e753e6ac100d724d0e0c1427c900d7799d51de25bcc00d7a7a399e3365c500db19d25c795a92000d70ff0b5ee3877e00db6a7579f243d7a00d75c77daa9a422000dbc78174955d1a100d7b02ab2d12363900dd127936d3b2dc700d7f685e867c60b500dd29634bfaca0da00d7c3ce749220ee400db9fafdd7d3555a00cfa9795800ee8b000d7ae5f01b9a474800d7afafb871422ac00d7b08cdd4b5eeac00d7e36dc6009a9df00d7edf0db5596d6000d7f3ee33080682500d72633fca0ed87200d77b006dbdd0c7500d7a906b5c2e166e00d963ef99e9b0ddc00d71080dc172ffba00d9ca262e4faa09800d75d37ab9b85e6100db202857443543000d7b123874056b7700db5b8a13ef32f6e00d7f7bb341be5e1a00db7670860f5ee7b00d7c5319071cbf8d00d9e40807e76ea9500cfbec6533c2b083⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨617,65538,0xd7a132422c7f4a800d7a3cde15b5a90a0000000000000000000d73fe928a4b983100d74b542daa4bcd00000000000000000000d3248b17594eb4b00d3ce6d3545752b400dbe8de6c411771b00d7ba90071a049db00dbf649047f382c600d7c20fc2ab36e8f00dbe85fc407b6fb400d7a59622e6ca13f00dbadd722423909900d752abad8b72a1900db20eff8cf8b1d100d524c4f51159c0600d3d793bef16fe7300cb89019222fd62b0000000000000000000d7a34d0d06c476900d7a5ea1c79f727f0000000000000000000d741b59744be1ef00d74d26cf424d20b0000000000000000000d327c99ede961c600d3d2191df64dd1c00db38ed36eeba2a400d7bc8fc24e9e84f00db422fb0260922000d7c42f9c7e0bc0300db39f7b58c0149900d7a7b358eb3db8400db153a9221f91c600d754823e2c02e1600d974854cdac778700d526bc61e34552b00d3210c1e3e8538f00cb4390ed4c7dc81⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨328,72006,0xd5d20ed703a940f000000000000000000000000000000000000d5106e939e9d8e9000000000000000000000000000000000000cf94e7b18f8af0300db9f07631916a4900d766492222f41cb00db6dda4b067944200d735dc68aba550d00db27b07cc9d671700d5d5dcc5760e2ec00d99e20283ae512e00d51cab0e212321b00d7985db1972beee00d145dd1c1e3fad200cfcbda542129be000c70e4a3e0847c8d000000000000000000000000000000000000d5d5388d4955d1d000000000000000000000000000000000000d511d42c6f0e423000000000000000000000000000000000000cf8d21db6b14acb00db0c2d914be607400d768cac02d59cfe00d9da87fdb98c58e00d738092e872386400d980d5578989bdc00d5d90b036b6c5ab00d90edc3049e641100d51e1e96dbea38800d70be4ba2356e9f00d142862d8bd7e7300cf208fdcd152b2000c5f0daa96e403f5⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨459,79500,0xd9285493d89c30500d57dbd8364084b700d7d80e01d49327f00d52693bdf09d09300d750dcd7a71828000d37f9255a43f65a00d59614a6017a5a000d17b9430aea0f7a00d342afca1ecd27d00cd179bd5ad6be3100c9d5c98a3ec1ebd00c1879c56e1a1bec⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨543,85421,0xcfe355c99e2548b00cff0e87f7b6396c00cff9d296a086bd700cd4eb4042e7576a00cd8460c494d7e0900cda2f60f885b9ae3ac5186d76c09568100c7c3946bd5c37ea00c93858415bbeed000d780db0670410a000d3377ee8eee7f9d00d719ee6d128ec8d00d1b9ca86de0355800d56a542aeed71e100cfffe55c7e1d35e00d37c3b1f4072b6e00cdb65e3fc6b237500cfe93620e57322500c96d5129beed3c400c7217f2a33702ab00bdaf6a585b75ca500cfe41d12e1681f700cff1afc8bea66d800cffa99dfe3c994300cd4f7f6ab30b57400cd852c2b196dc1200cda3c1760cf17b93ac51e20133cbbbf400c7c562a1801583900c9393f5c30e7ef600d5f74861ec0df5800d337e7b33bc320b00d572cb70d127be600d1ba64bf473721f00d3dee396a6abee200d1005652e0b006400d1fb4d4f1e9e15900cdb729a64b4817f00cf4d0b54761b97600c96e384494163ea00c582662aecc340200bdb1f9ae91b391e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨638,89725,0xcd29d414d6afe7a00cd320187c19c85b0000000000000000000c9982776e63cf5400c9d6cae834fc88c0000000000000000000c197c76779fcf9d00c50dd83d8cad65c00d50c35e6b82ea2700cfa9be35ddddff100d375af93ec3040200cf1e5c35523cc7700d1c68ec831157d400cd37b0e10ecf3bc00cfc92e1819b385e00cb004100611f28f00cd2d54366008cce00c59a10e14c23ffc00c34baad901d620600b9e003f3574f3df0000000000000000000cd2ac6f7778cb0200cd32f6b84516ba90000000000000000000c999c351cbb47ef00c9d877119f28f750000000000000000000c19d7a79cf40bce00c50f37d2d0c269b00d35ff629685aece00cfaaecc99cd422c00d1ed53c7747dfd500cf1f2f0aa12ea5700d12d5edeb4632b300cd38a7a374ceb4900cf31727c0b51a9b00cb011c41962ac0400cb97a4435af17a200c59b9c0749a8a2a00c1c0152fdca207e00b9dfff09dd41c3c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨678,92142,0xc9674caceff364a000000000000000000000000000000000000c5ff1a35b724262000000000000000000000000000000000000bf4156a26e8de4300d15298ca46722e700cd09d5f5a889a5e00cfcb855e885a35500cb5c137ee0b8dd500cf0fcd6a0fd561500c96f3d7fdc145bd00cd0a2e187bebd1100c7206b3a2e1ae1b00c952c0847189e8700c1715305e49c69900bf6aa62ba0c365300b5aeb32944a77e9000000000000000000000000000000000000c968f6e90ad2f95000000000000000000000000000000000000c700e0e8005e670000000000000000000000000000000000000bf44eb94d2db34300cfbd2a0c94f5c3900cd0af91f44bd87a00cf2fe89539fa82100cb5d99e41a98c0400cd6900fc9f406d500c970ec79e88206c00cb64158298c9a8700c721cf5bc78f61a00c7ca5b408a9b37000c1735361dfcfe0e00bdec725e14f181c00b5aef02a8c55236⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨738,93749,0xcd0a3ee5b83db5d00c93d261cafbd73f00cb64acb5161b63700c7966c2e85da61d00c99c30e7d3dc79d00c59d41d98b9725b00c78402ea307003500c327f66d57b24f500c3c000f1a33288c00bbece5bce88bd3800b9c81516a01427500b11a30ccd7f50cb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨539,95716,0xc18ea54ce34955000c19d44ed799bf0900c1a6dfa28d2de3400bda8f5133188e1100bdfca8c3236c85c00bf162cfbaa8274c3ab5275aee908f72000b7a0862975a7b9d00b91c8d4e644afd000c9ce8b78af1b5c000c565740ffe6d6ea00c92c0ba4efc774f00c3bc4651b0669fd00c74b0f7e4684c7200c1ad6abc5d9dbcb00c51ff7b2339a6f600bf254ebe9b8c75f00c1152cd3dba11f400b94b3df773a377b00b713228463919f000ad75da1ffce4c4800c194b8bea72127500c1a3585f3d73c2e00c1acf3145105b5900bdb2f20da4161e300bf0352decafce1700bf1b2b78e3c91363ab5552b2f8ecb3ae00b7af044aa04ca8a00b923cc5ef99d74600cd184f7daefe30800c569bdfd2f7930d00cb6baa7d00bef7800c3c1cda802ea2d300c99141df44e89e800c1b37e2e21758f000c75d06ef749b86500bf2a4d3bd4d314800c34ff23d278ae1100b9527d0808f5ef100b94d792e05ce57900ad8835e1f98894c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨776,97459,0xbd9cc602f1d95ca00bdab92236f0d4bb0000000000000000000b9c4a8d1a3174d100bb0f482f39ad1550000000000000000000b1aa564673fd61200b3ff4f16fe4e9a500c5edf6e05b1fc5200c17ad7705a793b400c53abb400746dc200bfce220979cc96b00c3555c86460b81700bdb5e5a8e88cc7200c129a3b2277432700bb2d5740c545bea00bd3eb93d690164e00b57cfd69bbf670700b33df8a2f6c223d00a9b396cae711e4b0000000000000000000bdaa5aa0f1b217700bdb94ab9a2738710000000000000000000b9db17c985cba5600bb1ae62a6c38bd3000000000000000003ab31d563d3a796a600b51583bdbecd2b900c92b59f08eb90d200c18498813a3ec5300c77d774432d1da700bfdac9fa4c014e200c59dbe0c9e95a2100bdc3b6c09858bc500c368bfefc5e1cdb00bb393646754949000bf824df4766d38b00b594374e3f0efdd00b581648344a47df00ab067fe0fa61c7b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨907,98158,0xb9b6ab92baf8ee5000000000000000000000000000000000000b709e2859d6c9af000000000000000000000000000000000000af4b4ded09e319d00c3004dac461f55300bd87f120c91707c00c144caf0c5e6f9500bbdbeb68ab7986900bf5fc3ee1a2631000b9c30d32d0ff3a900bd35c384f75dfa900b735ac21bf8bbcf00b9598863e9756ba00b161efcdebd251600af5d02c4d6fa28300a5960312a730d5c000000000000000000000000000000000000b9ce73a9708ba07000000000000000000000000000000000000b71e726e9acb3a6000000000000000000000000000000000000afb86c67e4b704600c536a624755da9e00bd9892cdff6170200c389a918a35d5ad00bbf1b75c550e86a00c1aa5a316ea19a400b9db1a5978017d400bf7771e200f15fc00b74b17b6238cbac00bba2cc5758cdd9700b18f3ff33dd1e3400b1a7038323af63000a706f7b1adfc0d7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1131,98354,0xc14003511be16ed00b9ad01f51fdaec900bf94a6436e74d4a00b9054dcd511b40400bdb46faf23ccd7700b5f1748fb6ae05300bb7addfe299087800b34d298a9ec3ae100b7918edc65400d300ad4ea328031c54800ad8754a4b4322ca00a1bc635a03c7487⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨680,117729,0xb3b1b347b5c0d7500b3c378a56b39fb400b3cf248a2795e9d00af86cf2554dbead00afd2118d49dbd3100affcf34988ff6413aa70441cf8e5ea5a00a96249768822a8f00a9e53717f9ed9dc00bf013e20d6808fc00b92dc733535518300bd0f821a59cbb4a00b7300d8e56a983d00b9e3cb8cf80b7a400b3d7182be72ca3500b75864b006ae72900b10c14aea63f68800b3230047d5b5d5c00ab1aac14cee964500a90cb5ee587a571009f090929c9097b2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨303,115515,0xafb4f7d17f4db2000afc5c6d922f340f0000000000000000000aba5cde8dff66b200abf756e0c9ff7800000000000000000000a35f9f574e4048700a5a72acb3a99be800b9e56f7a0705ee000b51a8595a546d4700b9053a9d6055b3100b322d5b4c757ee900b5dea37a6f56bb600afd186a9dab5b6f00b365f5ea86c74cd00ad16eb19d44214c00af549c2d5ef8b8300a73ed69e9f03e2f00a520677fb327079009b23a201dc9303c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,113998,0xabcfa2bf66f4dac000000000000000000000000000000000000a7f0a79b660bbe0000000000000000000000000000000000000a106c9febcb502300b5dd8cfd7c95a7300b11583e96fd601b00b504e2f644b2cb100af22b4fbb04822500b1e882e188dcf2d00abdd327f59fc37d00af776ebb6482cb400a920535c27691ae00ab71cfc833f5f7100a31f822c639dee800a135d0e7967c3fa0097066753e989aae⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,113282,0xb1e84d36548981800ad1a4939b33e79a00b10c3e05745387500ab294ea77211e9a00adf7b44701a74ce00a7e7680c55e10a100ab7dca4d8d8a6a100a5158ef00f4544800a75ff80d89482ee009d8529aa4ac5a85009d1b56999647f06009168dd30f09ec11⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,114080,0xa3bb9840909cc4900a3ccd795ad0f3b100a3d82b72e10688e009f8969bcda7eafd009fd7e8f50d7260800a102517836adef93a95be93b8137c9f50099447464ea75c100099bcec396da267800adfa451616ddefc00a92142d2d6fd94a00ad1310aa439156a00a72c4912fd59d8800a9f8e67164929a400a3dfe31b51e146600a76cd9757bd34d200a1108257f3b5b4700a326d8811e2964e009b03533a80186770097d87d9d2e1dbc4008dd4ae347789168⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,115143,0x9fc041c2e0c5bce009fd1183bcad700a00000000000000000009b9dc217d350117009bf1a96221d84160000000000000000000934447c4eb90fc70095880caa336e0ca00ab012abd8f2253c00a522683e628557f00a9152cbec456e5a00a32b3ce26d128ac00a5fb029c90365e7009fdcdadfea6c4c200a37514ca53a1496009d14e3ea7e222ea009f519f6d1c461770097269113c4bf5f1009514e6acccac5e9008b0bcf58d534a76⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨300,115434,0x9bd63e0011d1a5700000000000000000000000000000000000097e13b2752cb1560000000000000000000000000000000000008fed95055eaf22600a704cb22ae7e29200a12444104e1863800a518e688f0a7118009f2d7363d543e8100a3022918b20db40009be3fe3cb87c262009f81b8cb44a85440099194264706748f009b6bf293dc68b7a00930c60ecdcf303100912dd4c669729770085eb108a9163435⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨329,115588,0xa30b615f0cd8cab009d29581c1658bb700a11f8d449888a49009b32342e847e327009f0767d1c805c1b0097e864653d7fd59009b83b636166672e00950c3524630cd7600975a42a575ac9e4008d70cffc199bf13008d17512e66ca67600815788ef7f2eb1f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,116650,0x93b8af7398131d30093c9f7b6ad306270093d551713d7823e008f7dbf33547ec65008fc9996cc57db90008ff4d1aa0a7499a3a85b4c385414124a008936ecee1307a0b0089a918110ef56b2009f12f6bf75fc6e800992e36d634da16b009d24094b96d52e90097326c8ce54aeb3009b057d4641dbf960093dd0d188c4190000977045bb603eadc0091081f511ef5493009323585500c1d8f0089eef751489afc70087d9a8f40979c2a007dcb14bae582470⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,117628,0x8fbc87dbeaf0f7c008fcd5083b2dcb7200000000000000000008b93435cc87b420008be4779d2ad7a03000000000000000000083416c8342e1d6100857b590a677343b009b14acf9f184da800952cf409cd58996009923e44b1391bea00932f76fbb4318bc00970534290fb4149008fd909e447e01520093786fb89d2d7d7008d0d635f22e241f008f4ee53f45d1a5700871b63092fcc3910085192b980ba2d59007b08adf5e3039e0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨260,117702,0x8bd2f2608b7fbf200000000000000000000000000000000000087d733f676e59350000000000000000000000000000000000007feb89bf53642c0009716b9f37d4a9f200912d6caf559be760095267e83c4abbc3008f30fa7d58640cd009309924d7ef11b3008be09e18c5bb974008f85e2c2c66d97c0089130263eec8856008b6ada0abc5bb970083055f8b360e5fa0081341209ae0f3130075ea1320ef200ff⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117644,0x931cce5952db98f008d3227f2b0ef70800912d08d574137fc008b35ebed43e5008008f0f369516c62200087e6843f977ba3a008b89569708e6eab00850818a9863938c00875be55a1da7a62007d7029d58fd6324007d14bd34098ea400071559b30b868b08⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118278,0x83befba9129925f0083cf77029cbffba0083da76cac828966007f8ae69fa6985c1007fd2f0ad8dc5adf007ffbaa5a33bad0b0075f55a8c6eefba600795175992eef9430079bbbc5476e07e3008f223e6c5b547280089374d79aebb8f2008d3029b10161bcc008737831aa3e2fdf008b0d7796db33ca20083e1bf7db81939c008778be1d097c65500810aa130dfaf1f300832cdfe7744384a0079ff24130b710730077d51386daf92ed006dda573191df45a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118599,0x7fbcdd8a6149176007fcd3e4f0565ed200000000000000000007b962eaeba49cbf007be5639f2119e73000000000000000000073010c82a43aeb00075746bd5e646432008b1c7a10c92fb1500853046ce66d9b82008929719db388dba0083302f0405d8a2c0087087bf1281d592007fd8876fa3cf55400837b6fd4affedde007d0cbc7437c4807007f51569bba86f3300771685c9369ed0800735429db193be3d0063955fb3828ad8b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118284,0x7bc1cc8ebd7b1b900000000000000000000000000000000000077bc0281690872b0000000000000000000000000000000000006f092f7f738116f00871326f2e5a5c9500812643b16cf1c4f008520c032e8a37db007f27b2c2e98f412008302b782fdd06a4007bcef8cd2c07523007f78316fc418dd40079049fba27d6fd1007b549809401ccac0071b751f47a4776a00695e1f4990aaf40005b3e931a5fc81a0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118177,0x830b5dde2a03b55007d1e0a654f45f050081186708424c1e6007b1eea11a5bf065007df3318bf9f906f0077bae2de5159ef7007b60c994fd16cd80073c6b096fe6233800771e8d4010d8fb9006b34ef5b5f3a46a005f52f89e647814200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119510,0x735e8a059d397a1007373042822e23a700737e9c4542287b2006dd99a490f2f353006f3a42c6f52efee006f6065472cfa34f00617dbba3e2824310065d2cd55038238800673f8511a4456c2007dff8b22a31ce150079104fda0c86795007d07a26dcd6444a00770aec13880e5eb0079c33334e251cf400738682aedbeb9e7007724ac9f7fd95ed006f787cc17955ae4007166dde5104b29e0067726ec2cb4218c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121657,0x6f306168a471196006f414d4e4d40b6e00000000000000000006984bfc99a08772006b0a317c39b69af00000000000000000005d1f8996bde57ea0061e15a0a503c6b10079d12ec969e7a820073eb7007b2f374f0077d61da99cc2ead0071d7119325298f20075884fba66d46a5006f4c81d1e424b4f0071f51660425ca77006b366b1a0461a18006d50e7aa55f2fe300637dfa849dc6b0d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123284,0x6b0ae21d2dff5060000000000000000000000000000000000006576ce701bb300500000000000000000000000000000000000059287fe88a2f8770075969844e5ba7d7006fab0ad106f006e0073955b85a5fd593006d93688d9ea6c0800714d38eb68ea6ac006b170523c4c66c8006da68c8646ff7750065f363bfa10913e00692e54cd972160d005f1fb8f37b7de330000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124511,0x7159d04702550d5006b699d9de3c8a62006f54eee7d22418e0069513dec7fa68f5006d13937faceb79a0065c647cbcc7f9c8006952edaab1444ed0061652d028e3a62d0063ccf1ce21a566e00556275613fef46e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 98505894569943960573000765002719006839542888542685065167971

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
