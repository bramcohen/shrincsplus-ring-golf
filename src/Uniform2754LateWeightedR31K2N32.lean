import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,31⟩
def factors := Factors.ofNum 5351 10066 6042

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53c237305be85d00d53c237305be85d00d53c237305be85d00d73c237305be85d00d73c237305be85d00d73c237305be85d00d93c237305be85d00d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨580,65538,0xd5bff5bb674c55700d5c0b41edbb86f00000000000000000000d720fb3558c21e400d7238f415db8d760000000000000000000d73c4d9cf26600100d7501d726f2c43100d9051396f10c67b00d3fb8d4ce159bac00d95c77fc4ecc20300d552dad7f78b18c00d9d06a0af83769400d5c135d4b8ee92300db344399684e78800d7253218f356ab800db8fe300f803ff500d75c3d739b45d3300db9d13a5a41bdf000cfc5d346206fccb0000000000000000000d911163441e080700d9118b2ccc3f8a80000000000000000000d96026473d73ef800d9635151424d5950000000000000000000d9809c7b90cba5800d998f48c53ed03400d75dfe7188a8f8800d735990e03dd54300d7d31c446f278de00d79d4903d2ea5c300d937208ad48307c00d911daddd00ff5500d99c750f845639e00d96553f9491518300db09ab17db6b1bb00d9a7da9fc4ad2c700d9fe9ad2d947d3900d1d47826a87ed35⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨734,65538,0xd715b1c8f8478b0000000000000000000000000000000000000d5e3b3b83c5088d000000000000000000000000000000000000d38e91c7485e6b600db187353435693400d701a3f459b4bde00db2f80f09227f0d00d714d67c2749f1a00db3a74213f1817500d7169d148d2263500db2b3fc6650c55300d5ebfa7173beeb600d9bca2e497bd69600d3e08c765acf76300d3e2ff6723fb84500cb9938c96f744a5000000000000000000000000000000000000d9528c617fa7068000000000000000000000000000000000000d92697ab9a6ca0c000000000000000000000000000000000000d5e1d7cc931cedf00d97c8f7dba35d8900d93a50e02dad42700d99c73b010f495e00d951a699c8f017a00d9ac145b9ec239f00d953ad808ebf2f000d9988830d1e68bf00d92bad5f1582ea500d92f367b3b7729000d72349b2291afa600d337af9a92ad06700cde32c71241c0a2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨520,69741,0xd97c02acefb71a300d927c94d7aeb6bd00d95bd9a591050f300d9093911690fe3a00d925b320552a56000d7a4f8741d00a7c00d7b17fd3775ab2700d70dcc486d1cfff00d5c90b82eb19c5a00d354f42a721f34f00cf20c28b9758abb00c9332dda9388877⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨388,77789,0xd55ef64948d801c00d566690961025fd00d56b4d55f32087900d339de887c8600500d3600537b3189e300d375c2242050b373ecb4c0a06d7faec400cf122f45bd9430500cf7bbab43aa0b9000db9967fe2edbe0500d757746a73923d000db4bea9e762a91b00d70fb3a5e998f9e00d9e4dac3ada7a6400d56ea284cbbd0e400d92ca37c39b148800d3838d712a147f200d5fca6668819d4700cfbc52d22ee447300cd8b176c17ee0ee00c527af6bf76cf6800d55fdabbaf7736800d5674d7bc7a194800d56c31c859bfbc500d33af7aa476dbc800d3611e597e005a500d376db45eb386fb3ecb58074594bec1500cf13fb5eb1e33dd00cf7d86cd2eefc6700db1abfb42f1928100d7583164593b8d500d9cc892f1810e3700d7104e5eb57d51d00d951ae3f49a144700d56f86f7325c43100d7a5798005641bc00d384a692f4fc3b400d567cd8f713affd00cfbe1eeb233354a00cd0b76d3b8b75fe00c52aefc590e3028⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨619,83489,0xd3055c048e3d2f000d30ad69069ce6c80000000000000000000cfb486abf43c94b00cfe7238663cc1bf0000000000000000000c7eed1afc17371200cb48e493aa7e9b800d96f9fdfcf63e8200d52c3e8c7a0378200d91518abd472a8000d3b827e57b0a64000d774fee3530df9800d30ea2137805ef000d5aa0be1695f5f700d10453b50fce3bf00d34e1ba14ef50bc00cbf3a9a7b33334d00c9b0906a9cebef700c147fd4b53f9e1b0000000000000000000d306bd92517dee500d30c3ac260699410000000000000000000cfb767a1ac2499600cfea1b05f603bb90000000000000000000c7fd27b62cec04800cb4c5007feeb3e600d7fe4b02e7570fb00d52d9e3b141b06600d7828c0903ef9f300d3ba40dbbc9976100d7051af433e305900d31008121f8273800d52c0315371e9d800d105d69b84a60b600d1d9f1bc56dd8d100cbf76bd78cb4cdd00c9338bfed26bca100c1494aeef2128b0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨659,87135,0xcf65a20ed73dc98000000000000000000000000000000000000cd21ef4339656f6000000000000000000000000000000000000c58eb1906e137a000d71891f72b5057000d1c2aa5dfce442300d5947cf1b2e9ad000d13b129107810be00d50216e65ba043900cf6bed563d2b8b800d31445724e2528000cd3f35009da435c00cf86cd5ed3b2c5600c7c62cdaeb3a1e700c5e004a6d45fa9800bd27a9f75dcfa92000000000000000000000000000000000000cf6888fff2e99dd000000000000000000000000000000000000cd24b09b5f00b47000000000000000000000000000000000000c5990354b6210ef00d586a02aa95011700d1c5eb3b9aeec7a00d51b140fbb6d22300d13d6f5e534c9c500d36a9b36133e5e900cf6edae5ee8c32000d186aa3e2e0bcfc00cd42112eea11e9b00cf16bc4d5551e5100c7cbd340239d1ea00c559193935b61d600bd2a69c4a153382⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨722,90009,0xd30c9643a0acce700cf343900cf1b9c000d1779650394e8ff00cd9e0e8051db37900cfc9b2f22ff20ca00cbc0d9b6ca3975700cdc9673aaa0457c00c95c8993d6255c300cb19506a8d256f800c33b20e50e7c89800c1459cebad683c100b7a0b82177e99e3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨601,93018,0xc7cccd6b404b47800c7dcaf7aacc8e4600c7e71df38689b9300c502b26f00df4ba00c533fb7c18c07d600c550108224231fc3ebb8951b6f3c02ea00bf0f76a9cd4986000bf7103877413fd600cfe6d8ae223303900cb7cc95535ac9b000cf4592acbec156800c9e9303919ee65b00cd74fd99b1cbbc900c7ee395375595db00cb528a3201478e500c561e267ab8211300c75709a800faa5800bfacb7217eb7c6100bd7bff29f13b71500b50cbe10c1dd09400c7d0bdbe74c876100c7e09fcde14613000c7eb0e46bb06e7d00c506149e90db1e600c5375daba8bc50200c55372b1b41ef283ebba91755607606100bf14b781f69aca000bf76445f9d6541700cfdf0511a37be9d00cb7f6348554efd300cf4282f013dc87700c9eca4f6297059500cd73a29aba2f36400c7f229a6a9d68c500cb556c7e72e676100c56544973b7de3e00c7657df28c412e500bfb1f7f9a8090a200bd862d15e483e9400b513c4a9f120b12⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨565,95569,0xc3ef5ee341e597000c5000afe2d76a1c0000000000000000000c11c46ecb74c01600c151e4d9d5bc17b0000000000000000000b92aa57a59921df00bb52e80b21489df00cd15acab3995fcc00c7ad80ec3891c1700cb694bbfaa8b96d00c70bf7ea30bd60d00c99227a5ba9c59100c505deb3818c39100c769514fbf0015100c175b93a80fb33200c3938eb39f8d83700bbf424b6574929100b9d725aa09fe14c00b13c41c90fd0b340000000000000000000c50112f02a9a99200c5097a25590b0a20000000000000000000c12c0a0fb74625100c161ed6e1f5dadb000000000000000003eb97ff28e2f4852500bb70fecdacfc44b00cfe00850c1bd5a500c7bab15220d822100cf384c01c42278800c7148aa4224c9fa00cd5b9d5538b574c00c50f55cc161fd5100cb3850d0b650ca300c185eddf9eeae0f00c75cd3b133420a500bd099c7e644d89400bd974006627327700b16c75edaadc798⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1260,96789,0xc10f3cf6b629cb8000000000000000000000000000000000000bd55d6113f641e9000000000000000000000000000000000000b5d395c1aba68c800c92defcfead2ea900c3d08a2ebfc11e300c7847f17576971200c31ecba48ccb03400c5ad1e14fb219c100c11675dc79054cc00c383109ba3efb3a00bd8acae05e88eea00bfbef9a2304046800b7dbd7f4c63f69000b5f83fa48dade9e00ad2e93bbe944e66000000000000000000000000000000000000c122fcbbde3bf6b000000000000000000000000000000000000bd790752bc34ee6000000000000000000000000000000000000b7404e5228037dd00cd04fcf1f0321fc00c3eb9be87b0e64300cb4fcefae5069c600c3309aa7315289d00c972eba892b2a5200c12a6021221a33800c74e9233084c09600bdaefb44e8dbfe800c3825b3739450ee00b9161cad31b100700b9b3dcc2f496fbc00ada93f829fd9b09⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1436,97276,0xc916d2646117c9100c10e8fb3891877c00c764e5e4fd060e600bf4eaf2c10aaaf100c58749c3f6268af00bd46b4392deb2ea00c35af0e053de85f00b9c8c6fb20bed6900bf7bdba9258761900b3fd3e97e272f3500b59e622eeed590000a9861134bad5bbc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨841,118660,0xbb4026d6c571f4400bb4d0a23309521a00bb558105b8f54a800b72843f078b5e5e00b75f6221e4a322900b77ec9ed8a7e11c3eadc578dfa921d6a00b11dbf3b2ec9fe700b184b7a2afda94400c57efbc839f8c3200bfbd159d3bb5b6100c391f1358c15e8300bdbe9e4446ba0d200c165e200224756e00bb5b454e78035e000bf011248a6a285300b792b7b19e7848f00b9c1a14034a084800b1c3bc6c1d5488d00afdc18b43f29e9400a5d0bb265a3c5cb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨288,115759,0xb74a542921174fc00b756a6192281d8c0000000000000000000b3490ad3c0528fa00b3858fd4d0b85440000000000000000000ab2cf1a2e7c08e900ad58b1e7748c72500c16e79aa8643ffd00bba6084c2fb463f00bf8a417a539473200b9b2f1d48ef50de00bd6ad3f7397661b00b75f421bf7b6c8e00bb12bdaaf6ad28f00b3adfc41360bfb700b70d7b1514c478700af015eb2b16829b00abf4b23422ac32100a1f9570e8a725d5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨317,113925,0xb366dfa51f27be6000000000000000000000000000000000000af8b1c4aece9af5000000000000000000000000000000000000a7c198f0876060800bd6f520ddc1f02900b7a7031eaa3847a00bb922f7a9e9c1a600b5bcb5a682af1a100b97b0bea3a89ad900b370f8d2adb645b00b726fc4f4e89ae300afc74cc69b35c8200b329996c32c522d00a9d84d215c30f1200a90e069fc5d38cf009dcd5ba4ad09768⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,113100,0xb98005cae1dd86600b3b846314d1cc6100b7a71aeb217f22200b1d199eca55a4d600b58fe8c55ed56f100af81aede829b93300b3329bc8467d51900abc0a16f4732d9100af20a4e43ed834000a54e4e6d88d1ab200a3f6c02f86d478a00994e9db1dd4deb8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,113891,0xab677d0b951a75400ab7522e20efd2d200ab7e19892882fd900a746505457ed2e800a785c0c0d5840d800a7a9e6533e55ac03e9d8eaea2fec711e00a119b91300deeb600a18135b8865346c00b5971911a1b1cce00afcd7a08e6c2ab300b3bb99f4564748b00ade0fd9a4bcc62300b199ced97c9633a00ab8434de083cc0c00af2baef92e7141000a7c0d64f61dc26900a9f21f4f14bf2b700a1c08b70e4814d4009fb28a8bd89cc650095b17c1d62161cf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨266,114968,0xa772e7214c2ae9000a7806c27a93344b0000000000000000000a35f3226d8e9b1800a3a3ace1eba43bd00000000000000000009b2534d91cce5de009d5812ff0d40f4800b1a6778ac20c77200abd963fac28cd0600afc883853057a9600a9e99ca6121aa9300ada41c38252f58800a789dca3fb85ac100ab38969f21a92c200a3d17471af7c67e00a721cfc128bb36d009f00f8c007ec96d009d00bdfc8acc2030091f2a7a4b250db2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨291,115267,0xa38cc0e235e8d170000000000000000000000000000000000009f9f397723afc2500000000000000000000000000000000000097c1a74227f597f00adb56436d43b55800a7e676fc81713d200abd847aa0503fcd00a5f78c6b46396d100a9b499fa6dba35f00a397f7b1ffb7c7700a74981942696eef009fe241734432d8b00a33cfbc2dcf84ca0099db43bcf7ed54000991ae9dfee1386f008dcf386eca620e5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨322,115436,0xa9c97fde97a56f900a3f8fd26cd3dc8400a7ed1e68e7b8d0c00a304ddd9424c74b00a5c62200058e920009fa3a3f2c89588000a351527d41fcbce009bd50226893cf27009f3270800c6e2e50095520ed65afeea60095095f66d4ee4870089523ff5a59b4df⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,116524,0x9b82299d8b69e3c009b9103112788929009b9ac3c06ec8614009754b11d21564c30097970336afea5500097bccd1a70665343e8d9e67facb6531200911fae051ea707000918853f7d65ef5100a5df7686902c2ae00a1058c0ce5b7f4f00a3fe3eee9484bab009f09fcc4ce6edf800a1cb35bf21dedbd009ba168b9eb00447009f466ea610d12790097d4c7ce8805990009b07f388e3011840091c85fa3aab7a7f008fcd7bf8df665dd0085be4940b2d0961⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨234,117535,0x978c3545d1dbb4a00979acd8f1a12c2a0000000000000000000936e9df204119d40093b62bda0af8d0000000000000000000008b33c292f5c6666008d620c6c8ef04b400a1eb49f5681b7f9009d0934187b3f27400a103943c0cb359c009b0c1bc883b78a9009dd2b2a2ba7dc4c0097a4febae754ad2009b532750318f4430093e601f624e9d8f00973371871f24ff0008f072cea8a6b5ba008d12cd9c22c690e0083029c5e2db1fc6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨261,117636,0x93a6e1435a9220a0000000000000000000000000000000000008fb22d6ef1cddfb00000000000000000000000000000000000087d9562a85f6e6c009df7b9cf8634a1300990e4c42ae6d46f009d0a79f6aaff4910097121aedda8423b0099e29917c6647bc0093b2eb7b9ae9cf9009764f0502542aa2008ff833683774dd50093512c76ce85ba90089eb8581a9b212600892feef155da141007de4c69f1fcdf90⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117609,0x9b05c94c0a40b9e0095173a3479656f6009914fe8420d543300931b3168c5617700095f4e70800030bf008fbf50a1a25314900936dadc90d1c35a008bec2bd0e6518cf008f47bba9ff789a30085648a0f501b476008514295e249afc800795c8078c5c8eda⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118274,0x8ba1dc27001a93f008bb10385f01a99f008bbb206b96e9a7b00877680851aef8cd0087b9a0de6d3e90b0087df93895232aee007df12415078307f008149b575d759aa60081b0a12fcbfb6a000970f28500db64c40091208b4e938104000951c62cd0c1bed4008f2135a4566f6910091f996d2a6c0041008bc1d2de76d614a008f63ea0aabc739a0087f76cbb8eccb6c008b213ceb6ffbfa60081f1e81c6f66ed7007fdf116f39636ae0075e5ebb125693e8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118621,0x87b0b2e99307d500087bfe94dd99a40e0000000000000000000839a027175f61d00083e450146c3f7de00000000000000000007b66420b1d24a06007da0278590dbb29009311db67a224ddf008d230cb1a75cebd00911ef993c8fe140008b23f1b8ebd885e008f00bf5f53d74c60087ca63c4d3e552d008b74ca4115bd40600850a941bed3b1dd008756404f2cca42f007f29bccfe0a8f54007d28c426f5c1e480073244f516e09f33⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118026,0x83c90b8615e4f670000000000000000000000000000000000007fda4b33b0ec55e00000000000000000000000000000000000077c5da7278fc4c8008f12932107f2bcf008923fb43252f845008d2165168e40cd20087272309051dfa1008b05e2569bbdd620083d591addc7ec3e008784285a70b005a00811211c4fb3ee2e0083714d6889401ab007b0b6a89e01ff630077a8582d0d4bf5500690cb7ba2f8715f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117591,0x8b120b949a2de21008523831b961a5e700892185b359f27d70083273d6de3c9a450087059aab07556f9007fd2369d6e0591d00837cd075e1cc2b5007bfb8eaa9fdb21a007f4d4befd9f37dd00750fd4f724de6cf006dc7579cee07f06005fb5ed4ec7e6c3d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118511,0x7b86941e36bc679007b9c225c218d6e9007ba856ce6bbd32200772678964bf1d2900777cefd80782ac40077a781721fa3590006b53fea97a832c4006f9bc4214287a72007119a8b1e261e6a00870f337a8eff7f400811f832ba1f28c200851ac595cd2fe36007f1e06722fcafb40081ef0035e7622e5007bb0a7bda21acdd007f50236ad6a8fa60077c266069458b0d0079de6aaad815192007146750a5ba2d260063d815fd6c5248000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120137,0x776a2c11916fd7c00777c8c4bdb7fcd80000000000000000000730ed3f995f2fb800736184670269278000000000000000000067001935d5ffb4e006ba899b1f73d13d008301bc876d02c52007d0fa27348bd230008108d0d4fe4a0fb007b09dffde25431c007dc7cdc469e81e0007788ba210ea509f007b349399ac4ce2500739479f3fa2b3710075e39f3367d3ad9006d50b781e2b0ca20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121166,0x7355a89c06cd4bf0000000000000000000000000000000000006f1aa4fcd15e10d000000000000000000000000000000000000630814abfe61157007ddc74e64e1abcf0077f44a824f35614007be5991ce3edc820075e5b63116f076c00799ef941ded28ad00736366b0d37ca620077194e176e7da54006f64d960573a0c30071cc4c9fa93a6040067fb999962c68220000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121892,0x79b146c36cb33e40073c5c4242567b3d0077b673494e6f8650071b4d742eda725f00757203f43028890006f38ff979e45b930071e6d921370c9f2006b18b228983bb6f006d6ca4d35317040005f3bb3d54a565f20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 546757458054074986035499880732218923890261528711505766330699

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
