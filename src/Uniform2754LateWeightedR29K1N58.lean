import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,58,29⟩
def factors := Factors.ofNum 4285 5267 4462

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34ad634f999b47000000000000000000000000000000000000d54ad634f999b47000000000000000000000000000000000000d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨58,65538,0xd57a22f3391f32300d54c3c1af26fff400d5f8ab3691d17dc00d5bb848f0cc314700d750445b31f58fc00d7260a5ab67d2b000d7be682c7d6967e00d780623fd23489d00d92105d942899f100d7cba22b7ccabf800d91ea131634027e00d1e7ce3e57f2072⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨48,65538,0xd77a65348a4b80a00d77cff1ef355b7f00d77eb479aad095c00d73dfdc6a7492dd00d74b9472c92c67d00d753528c676107600d1f5260c0db67f800d5005cd9c17784700d547810c74af06200db7ec2af6338bcd00d75fbabd5e1438a00db9f42c8b04b31d00d77b085015435e100dbb04c77a41924f00d77fde711dc483d00db9f868efbb31bc00d7583c516dd447800db3eb6616da585c00d5730b10c039cc700d70173d89f2f76a00cd84fe3326322ed00d77678b02cc3fd400d779129a95ce34900d77ac7f54d4912600d73a36e72b6974c00d747cd934d4caec00d74f8baceb814e500d1ddaed11d6c25c00d3f4fe160ac9dc100d541a33db89c6fb00d90fbcfe404b11e00d75c51775ea650700d9273936093131400d7774b2a59d2ba400d933d6f4b373c2a00d77bf1ecc03d00600d928abe4ef366d900d7547571f1f48e800d7c6bb67a8cf78800d56d2d42042736100d35bac16903f7bc00cd6e9ebc3ac979d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨54,69253,0xd5ff64c73472bab00d70221ec16610c60000000000000000000d5413d0f2db6bf700d552847f4ea33350000000000000000000cfd4cc51099b19b00d18c2b918e24d4b00db92f0bd6d67b0000d7609887f5c192e00db736680ef7f73300d73fecc4cddeaab00db3e08cde29264f00d703cd84ede2bcc00d9e23ca60d7526600d55dbb32569dd5400d910df1136ce55900d30661cbf267e7700d3118d4204b2cf900c9f7584e7b5908f0000000000000000000d5f231fcc3afbea00d5f705705f96aa80000000000000000000d5355ef6614fca900d5467fa4a181bf70000000000000000000cf8bbaffdfbdf6c00d165d453eab4cbb00d920e7cd549669200d75945f702683d500d90b1bfc119540700d738d5f57654a2800d7cad0d14b435c500d5fa54b8537cdd000d75d563246e5f6300d5519dbf981a99300d58c1ca57c5662900d1e5513f954746500cf833cd4d427a4100c95289a67471cf3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,76846,0xd3f992b777463d0000000000000000000000000000000000000d313d3540ea9e4e000000000000000000000000000000000000cdc0dd7578ecd1a00db0927572f8d55800d5bfa2a5a5e8d2a00d9b6ea38cd6ac4600d56a913cb5dbba700d94b7d2a8cf266f00d3fe91b2e64af3400d7b34413574b40500d32233107ac139800d59c4d9655c1a3100cf51c97895d312800cf6f85eeaa48ee100c725cf031f6ce1b000000000000000000000000000000000000d3dd3844925db10000000000000000000000000000000000000d1f96f47b70e358000000000000000000000000000000000000cd55576c75eb5ed00d77edd3d175574f00d5ae27855093ee200d73e2900eeaecbb00d55a6bfcc4ebbbb00d5e22a3268c6edd00d3e21a53b027ac600d53e23c4b1375f500d30abc2f26aedb100d32e65cc65ea2ef00cf178ff68b6ebc400cd075c3ea52bf1300c5728fc6974b484⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨181,82502,0xd578c5e1abda17c00d38f16dd3eb379400d5240eb6976877500d32874e483eb1f300d3973a687c6c84800d171f22c873490100d1e6fa388d1ac2700cf60f873d277a1b00cf950f98c760afe00cb137fd0e4b790b00c93106de427125700c167c365ad14604⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,86942,0xcdd654492de3ce000cde36b90630165a00cdec049670170d100cb4ecea18ebf4dd00cb80b8291d104ea00cb9d289f627e49b00c38e013a807b75e00c5fcb35de087f2b00c753a211763c2e700d583aae1e99a36a00d1377f9e62fbba200d517643f72b594700cfb2b6a3531f46100d362275e5c2b61f00cdf1e0215c08d5800d17294b87a1fdfa00cbaf348aef517a100cdf046daef0fb7b00c787d3ab60bd6fc00c5fc0620ed1e11400bd9274d8efadb6d00cdd778c9b13453000cde49010e651eab00cded2916f36792300cb4ff3645b3d3fa00cb81dcebe98e40600cb9e4d622efc3b800c3960487d7e725600c5ff67e4d424a4300c754fc54f00a87300d3f5f21f6f0ca5200d138248bf92a67c00d36bcac0b83045400cfb3a080903722300d1cf47ca709486300cdf304a1df595a900cfe90571b564f9700cbb0594dbbcf6be00cd4d0fe87c8c49800c7892deeda8bc8800c54258fc1f1443c00bd978b867d8c997⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨407,90057,0xcb2fe88cb779c1700cb37d7f512f0b780000000000000000000c7b9d7232b5935100c7f5fa2c16139950000000000000000000c14fcd6b7c8d13900c3559ed721ce7a300d30e370b6afe97400cdac2ab2736b3b300d17815a49b78a5500cd2022809336f6b00cfcc13a9d77da7b00cb3d5c0118adfaa00cdd81aee88fbec000c90efbcb360773000cb4a0a821edec0600c3e5ca52e27aae600c33827060a8fec900b9f781d699e59da0000000000000000000cb314023cbbea8100cb3932edf4d1b5f0000000000000000000c7bbf2f6a48d68600c7f82d78149a61e0000000000000000000c14dcf97cd1776900c35714d078def0600d15ebd4e17412e700cdadf7952676d3f00cfeaf7a0b2e702d00cd2159c4aa4475300cf2d82c7dec603d00cb3eb947d83a5a500cd3785a10a6f31e00c9101ce39aa5cc500c9b7dc21d9c7db900c3e78192508e40400c1a1754f4a005df00b9cdad8ff1092c2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91551,0xc7879ad13552e80000000000000000000000000000000000000c52bcd9f316777b000000000000000000000000000000000000bf1d10b9430159000cf612afb20926de00cb15eef6030573600cde3fec138a9a5500c97063c65dd022e00cd23c28ce7922de00c78f8b847ff15f300cb27e8924ed8f2000c54ca13632abc0500c796d5cbc568f9c00c1005c1bbf8b36d00bf771c6cc2c10bc00b70afe23ead3c62000000000000000000000000000000000000c789d63383c0d49000000000000000000000000000000000000c52d3ce9f5428c1000000000000000000000000000000000000bf1914bed45a84e00cdcaf27264684b700cb17a0aac9a77e700cd3c443713da27700c9729468123a57800cb7eb4eefa643b600c791cda88610c4400c9869aebaebec3000c54e26a9190a35100c70ee03b0f9701300bfff51be7bc5da800bdec508c7d804bc00b5e366c4651d5cb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨539,92486,0xcdff266e41fbb4f00c766e396bf99bbf00cd5a50e2c6dd50000c5d58e5646587bc00cb9a6f3ae4459d100c3f1e9629357c6300c9933cfdd727c4e00c185c23cb6b654e00c700d43825d252300bbd99577a5044e200bdc8d036d4622c700b1e54d97b193c9f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,93745,0xc10e99b90b9a53a00c11768f8b98ab4600c11d32278a3f60800bd52c76f7ebd71700bd89e4b2c5cc52d00bda94bf6bab3f5800b5bb55e47f2f0a000b7cf2869b5e370d00b930e12a2b7f14500c91966b7a051f9200c3b6a5c939f9fb300c776fbf36eb977600c31962a033f5f8f00c5b0aa988e8cc7400c121234640a400400c3973a30bdafd4b00bdbd3964b3db75800bfddc2530e7863b00b95dbd79b0da08100b7c8a723557f40b00af8490abd87ddde00c10e99b90b9a53a00c11768f8b98ab4600c11d32278a3f60800bd52c76f7ebd71700bd89e4b2c5cc52d00bda94bf6bab3f5800b5bb55e47f2f0a000b7cf2869b5e370d00b930e12a2b7f14500c91966b7a051f9200c3b6a5c939f9fb300c776fbf36eb977600c31962a033f5f8f00c5b0aa988e8cc7400c121234640a400400c3973a30bdafd4b00bdbd3964b3db75800bfddc2530e7863b00b95dbd79b0da08100b7c8a723557f40b00af8490abd87ddde⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94643,0xbd3fff61e93fa4400bd499daf2fd34ec0000000000000000000b9a86a5ba7015db00b9e85746d8086020000000000000000000b350021bcacd0bf00b53b9d7996fd07300c54c345a352daeb00c101e0dc3351e5100c3b6e85a841ca8900bf483d1181c5bb400c1f860ca8f6e5ba00bd505100e96c8f600bfe2ca937bfdf8700bb097679d3d639e00bd37106881f41a700b5b9f924d4832d300b5273b505c14ab100abc9c343d00c24d0000000000000000000bd3fff61e93fa4400bd499daf2fd34ec0000000000000000000b9a86a5ba7015db00b9e85746d8086020000000000000000000b350021bcacd0bf00b53b9d7996fd07300c54c345a352daeb00c101e0dc3351e5100c3b6e85a841ca8900bf483d1181c5bb400c1f860ca8f6e5ba00bd505100e96c8f600bfe2ca937bfdf8700bb097679d3d639e00bd37106881f41a700b5b9f924d4832d300b5273b505c14ab100abc9c343d00c24d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94649,0xb98619bee8fa079000000000000000000000000000000000000b71a5da8cb2ff9d000000000000000000000000000000000000b1149a2b5ba8b1900c1852a98a7ce8b300bd2e156f01334e200c1018d21e43e85100bb81c8f7b9926bd00bf29f58ae56406d00b98ef681f9a340b00bd213a51c823b8900b73c1bf1fa67cc900b97c8039c2a634a00b1dad18e0ceb17400b15a1de0b65089300a7edf577c5357cb000000000000000000000000000000000000b98619bee8fa079000000000000000000000000000000000000b71a5da8cb2ff9d000000000000000000000000000000000000b1149a2b5ba8b1900c1852a98a7ce8b300bd2e156f01334e200c1018d21e43e85100bb81c8f7b9926bd00bf29f58ae56406d00b98ef681f9a340b00bd213a51c823b8900b73c1bf1fa67cc900b97c8039c2a634a00b1dad18e0ceb17400b15a1de0b65089300a7edf577c5357cb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨583,94479,0xbdcab81834a39e500b96456c30def85f00bd2ff916328fa7200b7c783a03a83e3f00bb5f3454d059feb00b5d4ed874fa9a5600b9508bec317257000b364a565bd9f60800b5a55de368397d100adbc1df61d4803900ad7567db89f288900a3ce36fad68083f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,100426,0xb323657c7d0a6bd00b32ce53f315454f00b333225b8daa98300af5778d86f2bc1500af8eaa5fcb3b17b00afae1d2fd95136872a796607ec28244400a9b84c790684eb400ab240f9c4b45e3200bb8e79a7690ccf100b70f750d0c7334800b9ef67ed9cf7a0e00b544d73b152aba200b90a91e5cfc04c900b337627560f8e0100b5d52d56480c15400afc211f1a7fb2b500b30487375e7818700ab50124cfba1e0400a9d7eba2dd15fd100a14abbb82ec66e6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,101509,0xaf5c2284c4e9ae100af667f44f7b63650000000000000000000abb2f9a67bcc60000abf35467d2dba4d0000000000000000000a5495fdb7f3225200a72d865b503423f00b7dd7aa7fb55beb00b341485c62cfd3b00b72637945cf38f100b17d96a1b3f1db400b53bd210a6a0bc100af6db74bdbc917400b31b1b9da6a742e00ad0f1842c50b4c600af572ad788e38b200a7a82941ba4105600a7390b4f335ef20009da3ded3ebe94dc⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101689,0xabadebdb7409f97000000000000000000000000000000000000a923c6ae3081b42000000000000000000000000000000000000a310acf941d030800b51e70ca297a3d300af7e6d0f2306be500b3610f3864ebb4d00adc706b7bd381b900b17cf1b397b092900abb785c21a9f50000af595f78e7dba1600a945f12851e87ee00aba9251c6244b6900a3ca1c8339f09a700a3746531c83f6e20099ccc529d59aa1f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101883,0xb15d0826402f3a800abcd8c3c5ada49900afad243fa1206d700ab11d03c8e310e500adcca993fb13ded00a9064bd53d0a5c100ab9a945b6ebf83000a5741bcdee990f600a7df924244b8885009fb970f92638860009f9c1e474144ab50095bfbb7c4716755⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102936,0xa51dde866a7d0c900a527269f465b24c00a52d3f2cbea0f5200a14c25a4007e15f00a180c3f80e2d2ac00a19ebf2da3a57f972998e93b84ea92d1009ba8c6ed9b458e7009d18b6d3f966de300adabf3beb88a90900a916c410d2f964300ad03b32b9d1edce00a745bdc516387ee00ab111eb67174fb700a531665e6b9e44700a7d6f6428ec7ac400a1b1c597445ee6f00a50265f52dace18009d4287b036b5209009bded5c64c6efdd00934598d7ab15dd6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,103740,0xa1585e8ebff1a9600a162855a3f8670f00000000000000000009da9cbb93884d58009de7864fd8739c600000000000000000009747ef1a28f35d2009926ce7b05aa7b300ab00434f84211d700a54a5d749a8468100a9353617308667d00a38051be57860b800a7456e1bfff8e2100a16997affddce7200a51ec7d1f7fd1bd009f084fde3cc99b900a157e0dbe06ebbe00999bef16347d0b7009941a3dcca0e07b008fa260c378b1f4f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨337,103724,0x9dad6a2acc15ab10000000000000000000000000000000000009b209b163d203390000000000000000000000000000000000009511c82abc8342b00a734c1b97504a1c00a18b7769c5cf71800a57554c27bf51d5009fcdcdd19a4d5c100a38bc371d718399009db6df728d0cd6300a1616098d74c2fb009b41987fc3d85f1009daeb6b3f8cff680095c4507b5d72d65009582f77d90bb0a8008bd1b249eacb700⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103789,0xa37ab8e1de928de009de1091e4863fbc00a1c95f53fd7e0b6009d187039df37fbe009fe305406d420fa009b08b251d71fce2009da8a05e8c5e67a009773f62bbd6a44c0099ec49bf3f433190091bdcc42aeca4ac0091b14549bad76500087a9b03eb3ed1de⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104431,0x97269ef36ca0a8c00972f968cf5b010c0097359284bba589d00935b8dc97fc989300938e48f8eee2eff0093aaf6e588e7916008b9a0dcb27ca31b008dcde0b3d9f43c7008f274840e9555f9009fccea3d84d48cf009b23fd060c0f273009f13e3a649e7fd3009950b0e48afe06d009d1f1049e28948a00973989091c6a6c70099eb75fb3f085bd0093bcfcf064a069d00970f313fc69d2a0008f50177b5c9fff4008dce1d2a2c58eba0085390bd1fea5e38⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104667,0x93590b72b59eb2c0093631b05fa3c7b600000000000000000008fa81ec2a4c3f9c008fe5322e7015b1e000000000000000000087f01d6693f7276008b174baf1801e8f009d0a1476661f488009750432ea01eb7a009b3dd3f51c997660095835e35f0693ba00994bb4deda905e600936a01e1bacaa5d00972207957e2850b00910699f61d300950093581cd6e49889a008b8be55258d81f8008995ca5a2dbbb63007d148354cbdd019⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104452,0x8f8e8b35a60819d0000000000000000000000000000000000008d005ba342b8a58000000000000000000000000000000000000850f1ea662d926a00992a5a08053867b009378ee10383bc0500976541718c267d80091b3a850c75c9f8009576245c5af54a3008f97b2d2a4f824b0093479f684a58e40008d20cb7bd3a88b5008f7aa85912c6e79008752781349f461c00818b1d49b9f67370075631f7ac78aeea⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104756,0x954d80027e32ff5008fa4cbafbe86a0100938cdf009355f02008de22d1485b3bd0009198cd5ee94afea008bb73d43c5008ae008f56319b8032a17008918d93b65fdaa5008b57c9806d623d200813e2a2f31ff73000794708b423c74f600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106621,0x8783e23508b24bd008798312d2406cb90087a3b0d97b5c4e4008343f150d6d5ef60083a3a1af007e55d0083d2bdb46c0d916007789233f975f137007be0bf9309f2aa6007d4910da27a98cd00916882ae23e735a008bc381f7d04541c008fa286442440c420089f57c97bfda66b008d9a8a710e0f8f80087ab869bd6bf213008b3855cbf5bd5100083f080a528ff2200085e57f49109cade007d7d7ff0e4701110000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109247,0x836d5fa7967047000837f34b1540d12e00000000000000000007f2823b7af2673c007f837c9f52e39b30000000000000000000732820c2f3b92550077efbb90061effc008d6ad4cc491b0ff0087c1b991e4d9fdb008b9a095c7ab9d650085e4a95a5137e5d008984d21d202872d00838b08bfb9d68e9008720b81303a931c007fbbc77ce8d3b640081e8dcc8c9762ce00798964013b44c0b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111120,0x7f59bac9db98d380000000000000000000000000000000000007b33d9ab99518560000000000000000000000000000000000006f315ba064d0b4a008959f843901695e0083a9b113093fcdb0087805a027b568640081c2915849a5faf008565f5fc36c6b23007f675023b6c83b80083075c328b537a0007b85a9ea87e9b4f007dcfedb2ede14660075285189eef88460000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112382,0x853f199779ae7bd007f86b54429f16f300835e17277d5fe7b007d97bb008642747008140143dc8317c4007b3c59175858a60007dc6ed14b192d0700773115f968bcf5100796ebf09c0c72b4006b6d0c62891d1800000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 654345986184706293812575380469047990562228324930012338838120239

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
