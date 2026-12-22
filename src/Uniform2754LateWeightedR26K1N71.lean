import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,71,26⟩
def factors := Factors.ofNum 4255 5077 4405

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33ee6f9f42500600d33ee6f9f4250060000000000000000000d53ee6f9f42500600d53ee6f9f4250060000000000000000000d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨42,65538,0xd5d7455cda4666a000000000000000000000000000000000000d7334c47083d088000000000000000000000000000000000000d767fed34c09da500d911fdfc84e642b00d50a403aba89ad000d96dbb14c7df8b400d5638b3b8d3de9a00d9e7bd5470806c400d5d7c712b77c89c00db447ff415b1f3100d734ef1e9ddadc900dba8670289f263c00d7741ed478236a700dbc98fd509773d100d3206a7a739df99000000000000000000000000000000000000d71f07d3469f07a000000000000000000000000000000000000d77613d7d05bc81000000000000000000000000000000000000d7b4fdca88057e200d572855e63ba59c00d54483e446fe67f00d5ee892bcc8487b00d5b13f9813d679d00d7499dfe37722fd00d71f5836a47f9cd00d7b6044eb118c5400d7781affa7fef9000d91c90d2f20188700d7c40535fbfeed900d91f9c3f1d96ab100d33398b9e981b0e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨128,65538,0xd79ed75b167810100d756215a604300e00d7c41816eb2cdd100d77203775bfb27700d7da5fb6511a17200d7797376da6251700d7cfa697934577100d758562de19ac9100d772389cd8caf9d00d58a1ebc0073a1500d3b3d2e2c6915c600cfe77c36000aa51⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨417,68744,0xd5ff6112a9d4df700d703075a4b6a59b00d70538c5868564300d53e410b1c80f9700d5569988f44e5b300d56478b94103bbe00cfbcb93e13b34a900d1bf25be0c2e3d700d31c9335ff330be00db8d17f2e9d32b000d75bfc2b3cf1d9c00db70e9898a1a2c700d73e9de7e967bd400db3fbb7f9841de800d706b743333938000d9eef9bb9f9d11800d56d462e3e55cb600d927cac284aebf000d341e88a72c6dd400d3d4054c4b4342600c9f28bbe9e20d7400d5fb9a7377ea87100d701240ab2752d800d7035575ed9038000d53b5ac548a571000d553b3432072d2c00d56192736d2833700cfaecc0c1933dc300d1b82f250eee86400d31917e9809330500d912500ad6ef82500d759a27d101640f00d7ff2339dbaca1900d73c6fa52fbeea300d7bc23da5e6be1700d704d3f39a440bb00d758fc0b48a048000d56a5fe86a7a42e00d59c63e75cb8f3800d33e6d3df42701b00d12d80d6e86475200c9d1f626bd4ed46⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨645,75729,0xd506f007583bd2a00d50a87eb3c41f0c0000000000000000000d31d5dfcea6680100d3323e9fe31efc80000000000000000000cd4a4d8ff6310c900cf31052dfb36f0300db0b3ba1a0dd58a00d5c4acaf083fc8b00d9c06c8f826a1c900d5746edb813f82a00d9599e7b238d7da00d50d01cab89746800d7d44dba46aaadf00d33ff058647b89900d5d37fab145e29600cf9ffe0484a2f5700cf4d9cceb96bc8000c7304d38cbaff450000000000000000000d5027c26029255800d5060e734e13e820000000000000000000d316f295e0975dc00d32bb577c742f4e0000000000000000000cd2ec6dc06a7f7800cf222f4b01cef6400d773a43606d381b00d5be343cc61ab2500d738f448c1cf0e100d56eda0fc5cbf2900d5e3bc3e31fd54500d508848422a64b200d5490f911c0e8b800d339544ec38d49700d3493c3978d8f9c00cf90801cfba7ef100cbc51e3c4d99a6b00c5e284b148739f1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨498,80838,0xd1c4fdcf8e85f85000000000000000000000000000000000000cfbeee62d660cd4000000000000000000000000000000000000cb1ab0da07a919f00d914c25d05fc15f00d3c9bbf4aee118a00d7b18f06b3e35fa00d35e0eb587ee57200d73342bed3d79f200d1ca8fb9041849400d576caa7509374900cfdc700ed98fc9f00d34091f4fa51bd000cbd7a24e02c937800cb9f04683adf4bf00c33deae118262eb000000000000000000000000000000000000d1b6c9e6d9fe7d3000000000000000000000000000000000000cfaba414459024a000000000000000000000000000000000000c9ede2e151a033c00d5829b1a5175cc200d3be8ccaa54fadb00d530223ab348e8a00d354bfc26a85b9600d3b079124cb9ab500d1bc47a299ee67800d309251ba90dea700cfc8bcc8a80a6fa00cfc7af534fd674e00cbb014f549a4b6a00c91cbdc186299cd00c1f00f0719526a1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨402,85031,0xd3509a4d14d7bb800d1768e7e0aac8b500d1f65f0ca86233f00d10d0e9c876578300d14db0c0dd09d9600cf418b3c123132e00cf762f2c9a20daa00cd218a3f7f1287b00cd17e222fec64ab00c78fb669823af4800c5533125c165b8e00bdc00818c97ba4d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨274,88771,0xcb894d02d94a97100cb94add2a23174800cb9c26dfc9b97e500c90b159fcdea12000c93406f8824193800c94b5b1956bb1058cc15b066a054d6bb00c3846d274c2ea4600c50014826dafe7100d35a8eb8beb7bec00cf142d9ede0a34700d1e89d5f50dde2300cd784dd71ebe3d200d12d3d400f6ced100cba13e39280e7d500cf303b3c85b9fa600c95a28cc232370f00cb80c924aa0fe1700c525f174c50abf500c386336b510c1c900bb56e8528ec84e100cb8a463e32e137400cb95a70dfbc814c00cb9d201b23501e800c90c038c79382be00c934f4e52d8fad700c94c490602092a28cc1610089c358b9900c3866ba82d3d0ef00c50113c2de371c500d1b83fc08e6d88700cf14c334e8ce15a00d1382fd414f0fcf00cd791c1041d5ce100cf82d649780b68d00cba2377481a51d800cd8a6c8dcbaa38a00c95b16b8ce718ac00c9fd0f1226a6f3900c526f0b53591f4900c1ffd11f59edf4900bb5a2d4b7a3cbbb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,91452,0xc7f27cda87f74c800c7ffec6460bcc6c0000000000000000000c5603b8dbc9171800c590f4f219cd66b0000000000000000000bf31ccd627376e700c11668d4c32a5e600cfd130ee34f592700cb6e4aa9a7371b600cf3e89ddd9d5abe00c9e463cd256efc100cd7df4a180d8ab300c904a24117d505b00cb7eb49a241fbf100c5b1603d4f21a2800c9045ed36b5e1e800c180d2cc67a411400c11ce4cd2dc78f200b7e1584550cca0c0000000000000000000c7f4831b60c60b800c900fc345615a8d0000000000000000000c56184649438be700c59250dc05389ce0000000000000000000bf2db7b3e0de01200c1168f0b528d37b00cf281928ace52c100cb6fd41e811b26e00cd97eba8797b20800c9e66130c2666bb00cbeb3195c41953000c905aa39d8c517900c9efc3adf3ffa8f00c5b2c841daba85b00c7550afc92b469600c1812920fa45ee400bf789b70db8141c00b7b4931da916646⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨473,92533,0xc540aaad907688f000000000000000000000000000000000000c1e8eadd2eed277000000000000000000000000000000000000bd0d0958fe9bd6800cd294686b75abaf00c7d1eabbafc12b700cb9327f2a08dd1600c7315f56119945700c9e0916f55cba1c00c547431b46f88e100c7e2d3b6256cc8500c30ee8b8999dd0300c54cf0436797cc700bdb7780a154387100bd7141639d4094100b5190721dc0f64b000000000000000000000000000000000000c54941e16065d79000000000000000000000000000000000000c1f7cc6f9eda792000000000000000000000000000000000000bd1899e7b23f6c800cf4cdfe0c93fb0500c7ddc8cccbbe1d300cdc36f334697cd500c7391569662c00c00cd0d0eece974e6300c54fdf89443890e00cb0e52b036ac0b900c31668b80c2bb4300c774cee8f9f792200bdc51ecda6cc84c00bf9d7960330d57d00b5101bb0aff5c0e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨941,92904,0xcba2fc2447536bd00c532d8270fafa5600cb1adbcc10584d500c390e5e37b09bb200c94eea2be08717400c1ab91a5f534f1700c74b51be3e1a73100bf58cc1755ed44f00c3b530ded06db4e00b9f9782733fb8b100bbdf3a7fb63f41d00b160aa40b3f516d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨599,98214,0xbf1998ec996950400bf2213f5f9cf41e00bf27a5d5ea1319400bb6c4f2cbbba8ce00bba0ecaca5c791300bbbee7695b804de00b511a60ee816bdc00b71292a651f222300b763d87c213718b00c75e6f988acb88300c1e446b278344b900c5bf2c2363f960000c12a4dc1de8a58600c3f33f8959b1a8b00bf2b71464768ee500c1cfe4c0363b3a800bbd1ed86486ea9500bf1e5e51be54bf500b79595d44515b1100b750401ba65614700af0e084b12d2b27⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨334,99303,0xbb6d72748fd375a00bb7731bb867ac480000000000000000000b7f641e89924ea300b91b4803e94bd320000000000000000000b1c3d84179a2e5a00b38d84a8e31d54e00c3ca24f5ab3767f00bf36962e58d352300c321aafda3ed5db00bd7bd9c089eb08500c142d139a7d452200bb7dfa1b788d17700bf31730f6cb84e900b930a5f86f0dee000bb95da0180f42f400b50e7ce8679cea600b3d154a0fad37c400ab5425f3adda40e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨386,99466,0xb7e84f0ec7301ed000000000000000000000000000000000000b567e852c8a0eb5000000000000000000000000000000000000af8b073a24edbda00c12ad322c453fa700bb91a15e0cbe6e900bf79ec5423c290d00b9ebff08363a6f900bda6fef7e8577a600b7f1f03a54e102700bb9346bd620fbbe00b58bc46498d8a3700b90c91ddd10d61400b13b9cb2503072e00b12a2b4e5c53ba900a78f8eedb6b2525⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨454,99754,0xbd8b9666e70320000b90711be50a465600bbf267bcef3bd5800b740d7f9699f6bb00bb14e747bd167c700b5413ccdcdf277400b902e12dbcb840f00b1e92e464401e0200b546d3f8279446e00ad4e55caa7c826900ad64120ada5674c00a3aa9f1514ef043⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨324,100899,0xb17be738895fc7e00b1874541d4a7e2600b18ebc7c5aea0b700addcf12710369ae00af110ebeee1663a00af24c3bb17099138ca753b959802e18d00a957259df6ce7e900a9bea48b09b602400bb06a9cf8d9d70900b557f2f93a17dad00b94650bf403d6da00b39cb2e1335ecc600b762ea479e722e900b193d297cfce66000b540f8d77b75db700af314518eef3b0c00b17f3a6fdfe812d00a9fdfba88b7a34800a9afff493eb503700a1462b79dfcff20⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨297,101801,0xadec0ff0a85c8c900adf92f1b2aa7b850000000000000000000ab487f1d32e64d200ab72afcdde24e1c0000000000000000000a52281c276d2fce00a5f9acc2560a97d00b753f5a949f491200b1b814dfb2aaab100b5a35933afc89a100b106777417e8cc700b3c7956cbec211100af0128359e3d17d00b1a3963c4c1e3d000ab8eba070e35e7c00af0e7503a5e465000a7579106b0e84bf00a7327494dc33fe4009db604aeefe2297⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨354,101900,0xab4879ea89e5ee4000000000000000000000000000000000000a7d86c4c2275552000000000000000000000000000000000000a3029df0dea51d100b3b9d9ea7f887e900af1bd3bbad54bbf00b310ba23b01496800ad53509adf7ec1c00b129d3c6bebb28f00ab4ef56c5f3643b00af14f38d6c484cc00a903b66aa6660a900ab68315c7571f4b00a397620e38ea12200a395d9e4fe4a161009b069ef731bd1d1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102088,0xb1239377ceb7c0b00ab731fdd000345f00af6707eb3a0a94000a9ba5ed31a138e800ad85ff40fbad4da00a7b11b57b36af2e00ab64d72c543a3a700a5435350e0bb3cd00a7baf08a22afbc8009fb9ea50872cbfe009feb239b2c09590009709b15b64b6acc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102769,0xa503cb7846cd4fe00a50b218b6c259c200a51006e097c787b00a1488f1f9ef94ff00a174a82892a81da00a18d96154f7e7860099d1a1e4fbc3895009be76e14d3b7d22009d337f7bd542fe800ad7cccc29598dd700a7e367bfd4f6f3600abd0b23ffef509000a71ceabb6c4134500a9f18786643fc4200a51344df9c9159a00a7bc2f881807ad400a19d40d00b026a800a508cd8ea810d3d009d5bf3b94306c85009d1d5aed24fdc880093959282ee50baf⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103011,0xa1437da5a5a49b600a14c242b1afee9000000000000000000009da9ed0e7b6dbc4009de1087417b99020000000000000000000972cc6a28afee840099348659e24543c00a9d481a807cda9000a52898229c22cd200a91d20d325cfb6400a35d20775f028d600a731ee6e491060d00a15210c9e7346d000a5163dc14e21195009f0289c782fdcbd00a1606dff92815ce0099aac98ffa1598e00990da8958a72812008bd22463c906f3a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102872,0x9d87cea28a0e8f50000000000000000000000000000000000009b0af6aca48761700000000000000000000000000000000000093535b4c331de3600a7155767a1558c400a15ef025178a29400a55210b77ebae6d009f9ded3eb7c46e300a36b2afb91998be009d90135f200c91b00a1494351145a83d009b29445b7e7eb7c009d917cf404db1d000957cb243be2bea300914b14273a271e3008561a1d925c3a09⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103352,0xa345e23fd03a794009d9b87f75bbb52e00a189d1bc8aae87b009bdfdfa6bf9a573009f9e8b0c7d1fe6a0099c179f68e8afad009d656c1dbea750b00972cb546db7f444009978be9c5de229e008f9089183be9b63008947a2f059b83ab00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105427,0x959d3f918b5c58e0095b207b507518ca0095bdcbfca451f5f00916bd2899e4ab700091d2471bdaa79dd0093025bf68d89f470085eeeb1d7c228df008b2e9afe20afea3008b9e423f6ef6572009f6fb3a29d3f9550099cc80dd1a564e2009db0730d33c512e00990399fb3b24822009bb0682b4c804770095c5d07e4195bd50099527c9ce5765cc0093124acfa267062009518802f8c606e9008be0447c22ee2a10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108197,0x9192860fd543fef0091a53291fc05d7b00000000000000000008d5b59946741fa6008dbe936c7c5346700000000000000000008174cb25214506c008738098aee65976009b7fdf75445ca1c0095db8273e4e17030099b6c79b1a19a8e009503aeef687df140097a782943c1f03a0091b1978586843e900954346dbb51fed6008dfbbedac892f300091220f2c83aaeec0087ef3ca2f73d5570000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110113,0x8d891596aee76150000000000000000000000000000000000008972deaa5fdb7b60000000000000000000000000000000000007d8069bd7499f4c00977a851b1728eda0091d15dd5d0d99a50095a921cc4cb26ab008ff3080418c6777009392e70b022adfc008d97a9b0ecabcb60091306af6ea631690089cd187963c5189008d18ae510e0d971008375088ce8611150000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111398,0x93689811e12f1ec008db91c8f569e97e00918fc5d802d5b6b008bd21c755168b65008f7388a4cdad06b008971f8f7e3350bd008d0e4e67da9b4040085744ce01d374430087c114bfd7991b80079cb8e95c2dee310000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 157074426602380069099583124088387404738663160479675225915443811998

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
