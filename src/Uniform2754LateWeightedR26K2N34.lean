import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,26⟩
def factors := Factors.ofNum 5280 9807 5956

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53401118816ba600d53401118816ba60000000000000000000d73401118816ba600d73401118816ba60000000000000000000d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨523,65538,0xd5c1e7895306905000000000000000000000000000000000000d72461bbbcb76d2000000000000000000000000000000000000d7514e0bc51ea9c00d905c541c26654900d3fce44c7c1213500d95d64dea0ccab400d553bfb3c81ec0200d9d1a8045f987bb00d5c2693f303cb3700db351ce6834547d00d7260493525541400db911be4fd10be000d75d6e0cf13839e00db9f160a537593200cfe57a073eec7cc000000000000000000000000000000000000d90b14b8c34f703000000000000000000000000000000000000d95af7f832c3f66000000000000000000000000000000000000d98f9a47a08565300d755e5200a9e6b600d72e45d50e6606a00d7c84cd06b4967800d79381bc0c6773b00d92feecdd7f8d1700d90b625cdb24a3e00d992f4065df3acb00d95ced6238a8bfe00db03a1781a494db00d99e1e3807c89f700d9f4174ad1c0bb000d1e8e07b84157fc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨778,65538,0xd97158bcb5230bf00d931860846a67b700d990446f09ce4bb00d9483a210651d4200d99f7ae05e30d8c00d94a48c5298e2d500d98cbf3afa0b3fa00d923a61fb6a9f9e00d92718b181e467400d71ca43f5de0dd000d33a58273846f7e00cdf42aef72edf9f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69717,0xd78e8b14527561f00d7946312f13c22100d7983999b809aa000d5c16127da961c800d5ea9ed80f21c0b00d7010f3c412de6b00cf407b6e92afd2f00d1e4ee40254855700d34a9401de28a3b00dd4ad687853050300d920a59559d72f200dd2dc304d74547100d902ca8c04dc7da00dbfba6be6c5f77e00d79ad6fd3a28e7e00db748fa29a66da300d70883e2c95506f00d98adb72160653800d3808101bee6c1200d3028029023861900c9264c51f50572300d78f6fe111a82d600d79547dfb06eed900d7991e66773c75600d5c2b1a0bccbdf400d5ebef50f15783700d701b778b248c8000cf460e70900b69700d1e7b7c123f620c00d34bf8c25d7f89600dbb9e40c1d1e64900d9213689d6dd6f100db9465b18883fdc00d90350c28719f3d00db5546b383b3b3100d79bbbc9f95bb3500d9f75fa95d5b45800d7092c1f3a6fe8400d90bd884fdc074900d381e5c23e3da6c00d1471820b63bd3d00c92de31aec4913a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨585,77514,0xd565ad4cb2b52fc00d56b665626da4670000000000000000000d35b4a6b96c858e00d37b0f4222612ac0000000000000000000cbc6442477092ef00cf22cfb9a816c0300db90c526faf12f700d750a4ca8f9a99000db46c0e6f2e52e400d70c317ef1e69fa00d9e2e08fece56a700d56f58fbbd92ebd00d932d7e10bbbedb00d38ff987238905100d7117f121a3f54500cfb3ef17a6d649000cd954061ee8ae1600c5487d2b0446c150000000000000000000d567619638ef82900d56d1d44ebdb5fa0000000000000000000d35d4eada81d43100d37d210105063380000000000000000000cbcfe9b655b773300cf25a700da7ecd500db0d98ae73bbd5900d7520d7945a9eb500d9b97d90c6b920600d70d5c5399870da00d94752bf5444f5c00d57111b7e9a6f8e00d7a2296f89f67b200d39213d50ef2f8b00d576846d190144600cfb7099f16d22eb00cd16556b10968c400c534cab44888cf3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨607,82982,0xd30f5a49a5e4ee0000000000000000000000000000000000000cfe1dddfe1683d3000000000000000000000000000000000000c96c4e87120aca000d97015a8cfeb05200d52d525fc64a91a00d9173d25300fb5500d3bcc70c1379d0300d77a6582786cf2800d3134e933aa897d00d5b0b3290e9c57700d1052be6089cd1b00d349b409452abd600cb938afebcc8e9700c9c7b888f1ae30c00c120ca103caae4f000000000000000000000000000000000000d31156431e78420000000000000000000000000000000000000cfe5ccd90ae7ee5000000000000000000000000000000000000c97096fe140c0ad00d7f1926f0d0dbdd00d52f504fa6993f800d77b53fbe49e02b00d3bfd274ab1147700d701f95eb5d892900d3154e830ac555200d528d4f108f5a7e00d107355bd92815900d1c7a7e64b9b4a200cb969f97cb42ee400c93cca98acafd9100c118575226beb16⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨680,87235,0xd58016f540eb70900d1caadbfb38e80800d515619a98e810800d13ee47f1efb0cb00d35f471e05a726200cf696ae282e72a300d16e439242858ec00cd2832e6ed3738e00cdd871b7a687d5e00c71c3d52e215e0800c52ac22ceee6a9400bb94db9a263009c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨566,91170,0xcb8319e58ffd23b00cb8fe3eab91c92400cb984a331e655bb00c7c1fb7e11d4d3400c90ae024330ff9200c922bd9dab0d7fa42bf6bb5cbb50325500c1ed54598d669ba00c34ea7323624c4700d37fffbbc50392400cf2ed30874807f700d3063fc6662e3bd00cd8de91b028253d00d13424860a5cbd700cb9e032c466e27300cf1fb173b49838300c931e27825ad7ff00cb2df2cd00b2d7800c38480b25453b5c00c167475fa8a101b00b900a8b441401ea00cb8669f4d3664f100cb9333f9fc85bdb00cb9b9a4261ce87200c7c7d71ddcc507f00c90dcdf4188813700c925ab6d908599f42bf88877f10551ad00c1f6de2c3dd30ef00c3536c1b8e5afe100d372632e6d3ffbb00cf30eb10e16f02500d1fd3d760bc730500cd90bfb75f9a6b400d12ce70c99eb2f700cba1533b89d752900cf1c49e0d98344700c934d0480b259a400cb3400de67e71bd00c389459bac89ef600c168fd83a6e51d500b907816798b680d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨612,94323,0xc7aaa47d29016d300c7b8791f59da2fa0000000000000000000c3f8809c5a6bfb800c52a3a96736f4a10000000000000000000bd0ffe652a159a800bf365c6369a2ab200cfca43c1567d6a100cb645d4fef164fb00cf2e4b7df7a733200c9c361d2f4b2c0800cd564534dd328d900c7c21c29e1fa67500cb39a5d13ceaaa700c548f08c1f5570900c76825b8bf025f500bfc82276d6e1e9500bdb0a72340076b400b52f6376c59d4f90000000000000000000c7b23d17d9a80fa00c7c0255689b69670000000000000000000c502891c8b12b4f00c530bf81b170a730000000000000000000bd2a48fb524f19d00bf425e4b243a40b00cfbb166082eafae00cb69965444a5c2d00cf26465ced0668400c9ca50d2ff159a600cd4ee8c6a33624400c7c9d5bd8027c7200cb35d383bd58c2200c54f9b9c97dcf5000c76a51af10c5b5a00bfd50a85ad013ea00bdb23b4ef571a7b00b53c58df862c802⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨657,95899,0xc3dc5edce2e3e20000000000000000000000000000000000000c13392c43932f1c000000000000000000000000000000000000b9b0ed9997bf79b00cd00fb7ec33e7e200c78ce9967a1a0b000cb4df597b0a459700c5ef7337bffcc4100c9759af4a22e79000c3e8961c3addf6c00c75639a9c6ff6ba00c1616a6edfd8d6200c393c0ae671afe800bbb6d4e0a38c3b400b9e3f8d4118cfe600b12519bea2d78bf000000000000000000000000000000000000c3f360a84c705bc000000000000000000000000000000000000c1477c7bed78cdb000000000000000000000000000000000000bb011a561c6f90a00cfb422d2ca6b77100c79ce8eb9a9e56500cf1b63732448b6700c7022a1470e1fb600cd3d07e9aecf67400c3ffbe5510b150100cb2267166d7926100c175d12764c4e2700c7569cf4fe460bf00bbe0aa0913c445600bd9aaf5a1494a0900b15f6598a94f03c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1542,96589,0xcbdd08920aa54a500c3cf32c0f4a51bf00cb33aef44c535bd00c32023b3cc465f000c954cc4edddfdf500c11b56eea8749fe00c7321456c1e7c8e00bd8e934761dfe4600c35525ee217b6d200b7a920d6d24be4b00b9894d9eadb4d6d00ad5796fc69d296d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨903,116534,0xbf0b341e8045d5a00bf15f118f6470b900bf1cfe8c412c28f00b9f269d5e9175f200bb2808a4cadf08a00bb42b7161ed139642b1934746da8c6d600b3e1f90dbad7fab00b545cec4e86a67b00c92a65c171a3b9b00c3669809c4e183c00c73edc10c3b8a8800c16e58d9f12c2d800c520f5befbd52d200bf21cc96cfd671a00c1a548c394f985600bb53a570be994ba00bd70e64f303dc6d00b579b810f340c0500b3a18bc86f2841f00a9a14edc41cf753⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,113921,0xbb12f75450ef2a800bb1d3ddfbf7da310000000000000000000b713a66b000d32900b746ddc2f509d470000000000000000000af0b28c373ff92600b126436487eaf2800c51f62e2b8beec800bf55695b2adc5e700c33a0a75beac63900bd6547b9cd0d10a00c12536821cd033600bb246c15a95539a00bdc1351a2d442d900b76915154a8737b00b9bb39c2f53232b00b1b364a8f5e049e00afb760a89f317be00a5c712b578b29ab⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨328,112290,0xb72a0f4f0404510000000000000000000000000000000000000b34baaa12ca808d000000000000000000000000000000000000ab904f8ed94a11c00c1205b267c6235d00bb563e4dba02e5b00bf4038962d5cd1300b96ccc5cdf8d17400bd31d086e89289d00b7327947fb7d1d600b9e1c4493b868d200b37e75d88ebe71500b5ec2855b171e6000ad96a1c6c5635d300abdca21022071d300a1a7777cea4252d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨357,111516,0xbd2d5bba7ba8b0e00b763f008019504b00bb50bc92a96304a00b57db6333ff70c400b942c63a092f7d100b340aeb4c58b3b700b5f65e8313ed26700af7b4c9d2533fa500b1e2fc7942893de00a92b15c1a477df600a7c403355edf33b009d44ca7232159a1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,112211,0xaf2cf6c176193d400af384fc383fe7c400af3fc3b09e2661f00ab191e259b37eab00ab4ec0c6f1bc97e00ab6d504d8b3307442a173382752a1ee400a3fde956344575b00a55b8a23f3c83de00b93fe74ffa14e2900b375a76cb0e98a000b761eeab3e35b7900b18b842fc4b2c8400b54c5934b9ffbb000af44d78c180671000b1efabbef88116e00ab80b4d4f28690500adaa104f9c817e700a59433a37b8ba3300a395dc907454d180099a5c00e44c2b31⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,113112,0xab3a13805d7019a00ab455d6e13427a70000000000000000000a733a7e55263c6300a76df8d18b87a4a00000000000000000009f13a386720885700a13ac4dbc4e067100b54db00b4d4fd1d00af8172a00567e0300b36ebca39757e8500ad95b01ffaaf56400b157f223d6b994500ab4d3ef85dbb67c00af05d598c895da400a794f162bc14b8a00a9f6100662918f200a1d34a67ca66098009fe3a1f0311304a0095e931f92214b07⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨298,113255,0xa75463976a41918000000000000000000000000000000000000a3705f6cb47e0420000000000000000000000000000000000009ba9cec69069fea00b15cba23f6209f900ab8ff82d48e278600af7f86792a32c3200a9a5fd6e439eb0200ad69f6ce1671d4300a75dd257cb0c02d00ab17e0b736620e000a3a9e4660346ee500a715f263b8a527a009db6883aa8db469009d0d260dc1608d00091cc8cd5e3c4108⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113331,0xad71402c1d68aa800a7a46140e79afa800ab95b16ac01910500a5bb09b86d0ddc300a97db9cdc542a1e00a36cec675d3163f00a722a66ce1a4593009fa4ce6f64bedfb00a3109d00b634c5c009941f7664dc8af60097ebb154a1cece7008d4f405dc8d1c93⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114074,0x9f593abeb353efc009f659791cb597c6009f6dd79d44d2b29009b4350f9529179b009b7cb5980bf6acf009b9d27a2ba179030091c7344f358894e00952b4e1f7915eba0095883ef6bcc4d9600a9844c4d16c17e300a3b8dcc30e5165600a7a67285ee0951700a1caabb65c51f7b00a58641c2f540b01009f734e46ccd0f3f00a31e120273f56e3009bb18b943bce7f8009de640f4e19328c0095c33176bb18b560093af1550742e0360089d45c0cb585c37⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114506,0x9b68e6abe7a9938009b75689209762c50000000000000000000976528b7a9f189c0097a4ed13087e21500000000000000000008f4a738126e08d200917bb6f59ef8c9000a58d29dc1e7532f009fc2326b36ecacd00a3af4fdce04d14e009dd43972830acee00a1907d90666c9ec009b7e0562a5a02f1009f2e3d2b442a9b00097ced65bdaa883f009b219d31dd3ad0c00930ef727cad36df00910c4b9af4ea88600871ad7ebc231b09⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114005,0x97801d2b7a4bf1c000000000000000000000000000000000000939fa0461c82b010000000000000000000000000000000000008ba47e143c27c8b00a1923b663006ce8009bc8181b2141564009fb70b11f9632c50099dda5b1023a9a3009d9bfa33ae0e64500978a7cb6b4d45d5009b3d07e471710cc0093df40dc24c57dd00973a2b67251c7cf008de9715d8c74801008b82a5eb43af375007d0d94bb15a520a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113638,0x9d94abff9cf216c0097caee9bfc54352009bba88fb68dfb560095e14bf2b0163f100999e59db7d4d8dc00938a367c07fed65009738e9c88972ba5008fbe8b1b109a5f700931ce2bc049d5820087f859b6d8319fc0081acdd5f2d5c89c0073c275f4ee6fd56⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114571,0x8f4c54633dd80ce008f5e8e68e5a0c76008f68e0539bf3e21008b04a46696d3e1f008b50b6c23f88872008b762a59b27d595007f3bb168ff410c300837e0fc030508ca00850553c10927d450099933bddfd8b67e0093c7af5a4cdb5330097b30489da224160091d5363dcd0177c00958a5d126b4b701008f6fe879a2d9388009315be445bbc21c008b8dd35430a6376008d9bb663c7fb7a500852ee2cd57a73e30077c803c4ce0347700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116182,0x8b35a27df183ffb008b453a0cc901bca000000000000000000085e2292665807ce008739f5ee2b6f473000000000000000000079db96330231fbf007f89f84c03d783600958174a027953fe008fb0faa550bae3a009399a0ab94c83f7008db678e8382340b00916cf59632d3180008b4f8fcd641c27e008f001cc6b5eb476008766e07e264b0b90089a1a9c7a4923e3008138691ebfc3faf0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117201,0x87255a15a48220000000000000000000000000000000000000081f900564d6ce8000000000000000000000000000000000000075ea6900796b01600916619bb8cbc687008b90ba60181b2b0008f7968c02120f3b0089926e145b3089d008d4dcf96733c6e10087310dcce1d55ab0089d4f6aad3de83500833e074fac7fd8500858e905c44ea913007bd6fb63386f99e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117920,0x8d472afb6314fba00876d2378dd1bd1e008b564d378725d9700856b8a5c68238ab00892ae9172b30dc400830dc435868db2700859755386031c8d007df666c1562592f00813c414756f620400732523157151adf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 558832755640588844168732173257174311882482140102111153398438605

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
