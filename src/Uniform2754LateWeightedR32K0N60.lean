import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,32⟩
def factors := Factors.ofNum 4661 7203 5099

private def p32 : Recipe := ⟨0,65537,0xd11ac6dfb8023a700cfc47165f336c3e00d31ac6dfb8023a700d1c47165f336c3e00d51ac6dfb8023a700d3c47165f336c3e00d71ac6dfb8023a700d5c47165f336c3e00d91ac6dfb8023a700d7c47165f336c3e00db1ac6dfb8023a700d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨137,65538,0xd7648a9d7f7b75c00d7658ac72a7ba2b00d7663304b3dd44f00d7a05cd98c7d7ec00d7a85c27581863700d7aceaadf48777100d734aad4134282900d7752e07162cb8200d79831abb51ed7600d9c5a397b79dde500d5b67795b14420300db268081026330b00d71beddea88f28d00db77ff0de78fe9b00d766a5a3b08028000dbd1f5eacc3581b00d7afceea3b893fb00dd0bca32b759af900d7ad9f7eb0754fb00dbbb2e7c1bb67d000d1a78568bde1c7900d76345dacffddf900d76446047afe0c900d764ee42045faec00d79ec485828d67900d7a6c3d34e284c300d7ab5259ea975ff00d732c2ae93b98cf00d77345e196a3c2900d79649863595e1c00d7b3b2922c5fd0e00d5b4fa596bfb25300d91b03630e5d5ac00d71af2e2535386900d96988a783174e700d76560e1010291e00d9c01874d21dc9f00d7ae3696319928800db00008b779a88b00d7abb75930ec59f00d98ab2c8a1473d200d19702ebd5fced5⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨207,65538,0xd78a4b68409a59a00d78c738489997a50000000000000000000d7417f2d37bd10e00d74b2cec3dc4b580000000000000000000d3a3d81f13178b800d51fc5db6ff34d300dbb3f26e309709800d78c8bd41b9e91c00dbc86e6bda732cc00d79b9d5cfd4187400dbc7bd04dd1556600d78decbd4a596c000dba1cd7bc2facc000d75163f82a350c700db31278f2b85ed300d556b31a273dd5500d70c68ffbbce0e400cf4312bd6b341510000000000000000000d7867f2ba2220f100d788a5674644b8e0000000000000000000d73cd8fb25f460f00d7467e8b136e00f0000000000000000000d38b7379dc904dd00d513485b1505bf200d9a828516346faa00d7899d4f47d562c00d9bcdfc36c61d7900d7984f1898d70a700d9bd0ba966b88ca00d78a1d589160de000d9991c9bc93e27700d74cb06586d8b6700d92a72dc42397a100d54a07973d5ee1200d3f69d53d7f4cd700cda3b62a2372a8a⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨156,70738,0xd5fb4ab869745e6000000000000000000000000000000000000d5464f96a8ff581000000000000000000000000000000000000d183c91a433d5ce00dba02356eeca57600d769b82adf4115700db780b8f4c2898400d74193d954c26ac00db3b6fcf48533b500d5fed386479cb6a00d9d5d1bd4f4ab0200d551f68d993b54a00d909698221f3b5a00d30198f47e1cd0e00d37ed6dd7a9137e00cb329dce0500947000000000000000000000000000000000000d5ecaca79894e50000000000000000000000000000000000000d5362b1a5c76fa9000000000000000000000000000000000000d1459e589a2217700d99893c842fe3fa00d763a30a3a838da00d9726158a31bf0c00d73aee1fa2542be00d937918f36def3c00d5f02d6d5d148d700d7d1e2104de42d700d541b0daeaf219a00d707496ba98ee6f00d1c265bed3863d600d169bab203c0f6800c9ac4eebe554068⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨274,77743,0xd7fd73de3958f7c00d5a1377f6ab9c9500d7a42931896580e00d54c18e87c7033800d73c642e808d8dc00d3c81374cb991db00d5a0dceb224cfa100d1f326908a79e0e00d3904688b09fb3700cf07fb75e8429cb00cd864a046a0020a00c5c4782631d1bd9⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,82945,0xd15103647cb365800d1591526732ae7200d15e61e1787ffe100cf15d115c18fdeb00cf391bb5982730600cf4d3783db0280d00c794147673f978b00c9f729ddde0abf600cb4d4ca246f268100d7d607833a0740800d380c50390e92bd00d764e95b85a1b8a00d31c4a59592a39700d5e4b589f30b2c200d161fe36519093e00d5169e122d98f3d00cf59fa20c2ae83200d1b67eb8ad2a80200cb7f4faa2caf0c600cb24ee3f465fdca00c1d96f00cd812ad00d150405fc538ba700d1585221bbb03c100d15d9edcc10552f00cf14f7b9bae7f2000cf384259917f43b00cf4c5e27d45a94200c78f16fc96d68dd00c9f4ab20ef7949f00cb4c0d43cfa9ad700d5d2a4ba9c6bba700d38003e8204500500d56412adce4837f00d31bb979ec9ae2700d3e5740ab9a4dd700d1613b319a15e8d00d318f46d5260f4500cf5920c4bc0696800cfbebf091f8582300cb7e104bb56651a00c919bad9fbc1bea00c1d3dcc6a1d3c8d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨477,86506,0xcde9068a3111cd300cdf3e5b71dd7b3e0000000000000000000cb9178aa785de8f00cbbf494034bf6f00000000000000000000c55afba37cdd9c400c75a19b7a016f1500d5781969b96722500d12ee096f862c3300d511c4fbfe19ce700cfac5fe72ef376000d36381dc53d0ac900cdfb70785985a1900d18a43659a7aa4d00cbdda6e578910bc00cf341435d88b75d00c7e5b9d5a65f87e00c7594816a38181d00bf2630d4575b1860000000000000000000cde639f40cd92b800cdf1149e783e4790000000000000000000cb8de3fcbd9ba1400cbbba32577e10360000000000000000000c54d685d57e2b4e00c752edb58e57fd500d3767d676329dd400d12d94fdf6e61c000d311fad75adafcb00cfaa62e5ac6931900d164ff7f6c9d21200cdf89c4d2562ba200cf8e291d64fd59400cbd9f5bbeff4c5500cd392fb8ee0097300c7de519f6073bf600c552d56c43c2a0000bf00956df872435⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨525,88536,0xcb57aa2fa784600000000000000000000000000000000000000c91ee21c60ca3e1000000000000000000000000000000000000c32fc9f26c412fc00d3140398db06c5200cdb88c6eb68ebf500d188b449219688600cd3031da82aca6b00cff0d8827c85d9f00cb5dad2a43cd31400cf0b36a7c78c8f300c9398aaa4f89df300cb8c6d0b3911e3100c5099f43182eaa400c3abec2101de8aa00bb3e93fed87a201000000000000000000000000000000000000cb53bb5d6904d07000000000000000000000000000000000000c919bdee6399069000000000000000000000000000000000000c31c35a465a390b00d11345f40d474ba00cdb518d8108a52a00cf89acc7b98312100cd2d79d3150474400cdf3c1dd2a7604e00cb59b7cda079d2600cd0e533ab7bdf2f00c93448e9b8b6b8600c993d8d909935d700c3fdf3ab60429dc00c1a56ef08c5cfb000bb0d91ae65bdd1c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨468,90140,0xcd7f3bfd6b58fc900cb2c0d77c8a092900cd0cd50dd9aa34200c9946d9c2c43f6d00cb4bec0e689d5d000c7be0686dbeecca00c9576042291f7fb00c56e7a0d8f07c9000c5d4e1c7e8bdc2800bfd095470da7ec500bdf229f7efaddaa00b5fdab2f7486f43⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨386,92077,0xc3f93ab3cf651ab00c5048196006794900c509b06b18acc5b00c1446892d8613bc00c1783b07824ec2a00c195c21326ad49f00b98458a06d90c2700bbbfacb6ee9472800bd27bead296e39900cbf0f9ed7a9186300c786467f1aa027b00cb51547f532bb3500c5fecbe32312f8e00c98de547055301a00c50d38616031a3d00c77f312504879c100c1a87ec625bbf5900c3cb8376e47293d00bd53c0b88e6369600bbb255117d97da300b36abf350468f9e00c502ab2d7ce5a2d00c50a8f69959aaa100c50fbe3eaddfdb300c14f6d0fdf1ba9f00c1833f84890930d00c1a0c6902d67b8176b9c391253128a1800bbd5e65d4b8750d00bd32db8057e7a8b00cf16e9839305a3c00c78e25844c5169e00cd7aa1afca0295100c7049fe516d450f00cbbe9cd16f61e3500c5134634f564b9500c9ae1bd164cd96700c1b383432c7663b00c701e32bbd7d7d700bd5edd8bbcdcd8700bde782abd9d069c00b38ca709486ee3e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨729,93577,0xc1324079a27cbda00c13b1aa562655c00000000000000000000bd9e8ccd0feb3ad00bddb209165601f20000000000000000000b7497cf1e1dce2500b939c3bef48917c00c932beb3858bce200c3de96e9164f05c00c79a2881b7de36600c3347d080ca152a00c5de092d689266300c14144681d3348f00c3d046c4f514c7700bf01bbb800d2fd000c12fe0d087afa8d00b9b5176e4dcbfde00b9295e167ca512200afce4f5222e73360000000000000000000c1424bf788e782e00c14b49fa3a5ab5e0000000000000000000bdbd4b86575212d00bdfac1695eef4c50000000000000000000b7994d7d5d070ba00b962215900cd20c00cb584d3cd06da4400c3f2f509ff308fa00c9cc606759b953700c34248519df88a900c90c484e87ec09700c1518c27c90463b00c7048f77913b45400bf11d3e266c1e1200c355157f0fcc92a00b9df8d4ec0abe4b00bb4dc6b38d77e8100b12a767badf68d5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨810,93945,0xbd7cf882900ff87000000000000000000000000000000000000bb18bcbb27f1266000000000000000000000000000000000000b51c5cdb7395dc000c572c027cb1985c00c120bff7599f58300c3eeb9009a8e22b00bf73f946caa5ad800c32108dec47cc9200bd854feb9a22f8200c11bbe1219c2a7600bb3907146f8449900bd7b0a012ca31d000b5e38e0ef317a1500b571186366fe42f00ad0216df26f178d000000000000000000000000000000000000bd9e7cf5a621652000000000000000000000000000000000000bb3a631b96b9ee2000000000000000000000000000000000000b5723edc691de9d00c7a024deaa5f6dd00c134f90214be9f600c715a5bba2bd3ce00bf8ff5557e3261800c5446c4ccadb70600bda72351e40dd7f00c33e7b9fa11a14800bb5bc6d52708ac700bfa97282c17235b00b720bd2688026bc00b79e4937d2a274600ad6b377f30eeea8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨897,93948,0xc3f6a5a22635f8600bd817be2476e7ff00c34f3c581a56bba00bbf49669e89b00800c186b1db4256ec800bb092e7b3e2668f00bf7abc598f895b600b7aa60aac5a007700bbe376c725b41b800b33bbe6d31f7dfb00b3cccba3d1e724f00a98cc338c799ca3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨512,104208,0xb7ac47cfd8ae52000b7ba1b9097d0ad700b7c3305f8fb75ef00b501935abb8e56b00b5289cb4b5e04bb00b53edac7fef5a5976ad5f0b3751683ad00af616216c4c31d400afd09b309f57d6d00c14173e511091e100bba40662dca8d1000bf82a9989cc362c00b9e73f0b0c8c40a00bd956bbb0f0487000b7c9603fee1d8e700bb618cf4013e9d700b54cf80989e9a9c00b796ae8c6fb300400b10a567b7b90cff00af9ce33e69dabc400a723babddbbb31a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨299,103550,0xb5081839730ea7e00b50faf1e6523b020000000000000000000b1532fa46c877cb00b181e05930641ab0000000000000000000ab0efef7ce3a19100abe90d19b0bb08d00bd7f4c1d345d6c000b7efff29f1aa48900bbd0586f410706c00b72229e7256f3b000b9ed7bb4e6287de00b514f870bd08b7200b7bb94c079a47a300b1a0ef59671d37a00b5144beaa08f72000ad549426fb6298200ad0c100153101d400a36313578b70bef⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨354,102952,0xb150fc10a85e53c000000000000000000000000000000000000add25f8deda6dbf000000000000000000000000000000000000a7c34f5e62c1f5100b9d4939dfb8d02700b52db8ff0a3693f00b91dd941ea1f71400b36408803a6641a00b733196d032a31d00b1582906832ec0700b5176e3fe9feb2100af0293328199fe600b15da8b143c2e5a00a97635fd9d850b300a941475f16cd7b4009f87d5f3f118531⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨433,102921,0xb725924dbb9e58d00b176e80a4ec107100b565d65e908269e00afb9a0a6ac2d99100b37e79b88ffa02f00ada6ef01eedc5b500b155321c32471dc00ab2edea1c2fc17900ad9241b880c691800a56f851aa7b1af400a567e12bbf9fa60009b8109637904fcb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨292,104021,0xa9d8ab3f9f135f000a9e7a2885c982cc00a9f176cf7d2625700a713c28d7c0cf9c00a73e966e740c68300a756fd8000c56d5769f52accc7dc05c700a1641d4da271dc800a1d5e20372c693200b371e496a5e938f00add16fff3a3d19400b1bcb94287bf44700ad0db20869c494000afd0e864b1ed1f600a9f829223d026fc00ad8ff60ba04e04500a76679aa6bb509300a9b95288c6a1bf000a30dc14a0cae57300a1a4e79e0ef665100991751c412bdbf5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨265,104965,0xa721f02bd9b6c5800a72a421018870890000000000000000000a366dc3c6a9272200a3998990f53eba600000000000000000009d18a10eb30ea6a009df20263198474700afc5a9f2752e36c00ab1a5d45b757e1d00af0eb5da84431d300a9452ae4e2846bc00ad1a836406d5e5b00a7300d39c7973ea00a9ef0611c2e9bc100a3bb43c978b44ec00a728b3c16c5cad1009f5ac04c2726c83009f1c0026f12285f00956810c928ef271⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨327,105082,0xa36f2364dfe003b0000000000000000000000000000000000009fec050a0e7145500000000000000000000000000000000000099d82488f64034a00ad16ec413501d8700a758d6968b8810d00ab4d1a6d3f3bf6f00a58dfb741e95a2000a95d76f341d2f6500a37702df061ee3e00a7356b9bc73ea6400a111546e7cb424900a3777fb0064ddc7009b8127877a74030009b5962f9481050c0091976dc32eb30e9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨391,105252,0xa95c46727fad7be00a3aaeee153ebf4700a79efe0f94912b000a1eb6c4c372499d00a5b12d1aeedc5f9009fcb4370a6e43a400a37925866be432c009d40de7ef56c6c0009fb32ed1691f2a30097849eed06a58ad00978b892768f53e5008da1465be8711cb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨256,106275,0x9d01e74396da1eb009d0a07757b503bd009d0f5dabe2277cb00992984ba38cc7ac009956e42fd3cc229009970be846223c7a7691765e5c1ef938300938197faf52bb1e0093f9e4dcd94f83e00a5b57258957002200a108937b6d8027700a501786b8cefbfd009f2c32b5aaa271500a307a4d3985b835009d1300767d5af36009fbd4e6f2c574d00099812645af4f372009be6dda3168cba8009521c267cf928820093e0c30efdfd4cc008b38fc73c5540f6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,106997,0x993fd5826207a53009948e5dd0bceafe00000000000000000009589a0accfeb5960095bfbf38dbe324e00000000000000000008f3d43845b45917009113895bcf5bd8900a30c8e41b2b4883009d41f365c0f085400a13aa2ffd8987aa009b6c198c4ad4646009f42d44432ce47d00994f358b0145194009d16ec7311153700095e3c082ce25ff000994c476dcaf681200917bbf1b6bcac7c00914bd37ece3e81e00879d6cbf8a1e32b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨293,106876,0x959a5e25db594380000000000000000000000000000000000009311f4df9829a660000000000000000000000000000000000008d0f1825db7bbf0009f4c3467e61907000998c361101fb123009d8665d74daf2270097c236982c81087009b93cfb7c00ab3b0095a301dcc102482009961a19671b46b100932f6584536fafd0095aba887f261292008db0e61072764e1008d9c8704bf244360083de2cabc2f63fa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106858,0x9ba28ed341333290095efb884ce0cd510099eba8fd5ff68d60095196eec305a5990097fb0bdddc4b2620093046682cd8bf8e0095b5c6ff4d7acad008f6af6d966fa1910091f991d52bb77050089c259ff4ced0180089e023ead30284a007fd0e58343afb7f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107450,0x8f1e9a8ceb53cba008f276ce448ff502008f2d4ffec37c712008b47d5d30d28c99008b7956dd1b819e8008b955331d79b83c00831cfb00991e359008591f6f521a80da008709fba2a9ce6090097fcd5d210b5bc900932c252578d4775009727c869d26cbae00915069ccd2def3200952b8fde1fa4900008f31360bd812e8c0091f4cae6d6d0b2e008ba6e9a0dee0574008f0e5a361a18c300087333594096fadc0085513b573c6a64100790b5e3f4df5ff8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108045,0x8b4612b9a3bb13a008b4fe5f9f3d098d0000000000000000000877b4c66d34751a0087b608c634187aa00000000000000000007df436aace77baa0081a44e32133f86b0095213804bf29e4f008f53fe2ddc8a03600934e8aef4f36077008d7b62a92d23c20009151f27eb4a515d008b56a3e47aa65d5008f1d45bc83259370087dc87fd26de5c3008b40b105ddc1865008342177f656b418007d8e367228f50740071513c343e97083⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108294,0x877398f25f608bd00000000000000000000000000000000000083bbcb482edaee100000000000000000000000000000000000079f6de04e24b43b00914583d75e0747d008b7e43439f1d8c7008f77603ec695a7b0089a91aed88169fa008d7926bc2bde7e300877c60624f74197008b39d433d2630be0083f8d01a8a2830100874e6b2a18b7d26007deb7ff0d986a5900754e27e1ba0208600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109208,0x8d6847a1d88a51f0087a599a12d0c87e008b9a691854bb0ac0085cd98c881473f50089920b115987f1d00838d6edfd09cb6b00873b84a8a3007b8007fd0ebfa84c6ce700831b277e162c5f4007724362e930438d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111744,0x7f4c985f92a96ee007f5ef882f4652a9007f69600285f020f0079da22b41a240ba007b3c45378cbe057007b634367d5b78e0006d6911a440c88300071b98875601049900732e39360f2f98800897bf06706b5a3e0083b84ec4177b90f0087a394ef8bea1dc0081cfd52eee39d340085836f9e07b91a6007f7076dd133d01500830ec3a507fb77c007b7be5abe5ebcf0007d55e39da6e1ac400735e615c4069b100000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115175,0x7b2427fe3d5787d007b33cfcaf85b5310000000000000000000757b70daf1e8eee007706bb631e8a24e0000000000000000000690ff8f0098d66b006dc74b8a3963b1d00856f71e1ceaa013007fa455400dacff80083883879cd6e822007da9fbd6c90c88700815a17379c6218e007b3e3001e56dd25007dcf88595adfd5b007733af50bb6260800793b6fd9519c7c5006f694d1da1f21fb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117922,0x75fd6697b329eed0000000000000000000000000000000000007166a247ba7b0b20000000000000000000000000000000000006518730f7f5d87600814b2bd3170e63d007b76f68e6e123b2007f58dd0ffbbea65007971de3bff7a4ca007d2782b6bb40ea000770a1de3c9d5139007982eff2d0089fc0071e4741c00744ae007516d91603c86da006b1025bc704cedd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119940,0x7d1c4c45fdbdaa400773f7ddf2f6f46c007b229ead8e72af8007534a3ffcd106f80077e5746b8df00330071ac1386bf5511d007531d30821a0963006d51fcd39456905006fa4c4216eece1200614f4558bd67a710000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 242077216729441910257805777028367790733903564695669612201626049

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
