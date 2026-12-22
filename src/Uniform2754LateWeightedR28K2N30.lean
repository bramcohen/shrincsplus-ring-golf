import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,28⟩
def factors := Factors.ofNum 5432 10352 6137

private def p28 : Recipe := ⟨0,65537,0xd19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨575,65538,0xd7cf7c3810abff300d7d0ec5ee8ca1a700d7d1de298a7a23b00d901846d7115bbd00d907439939aa00300d90a89da0a2d91200d727730d00af44c00d7842a58fb1089c00d7b67cb4eb677fd00db32cfcb7ea3cc900d727e9a20898a0000db899000a7f3d8c00d77a11f07f662b100dbec6d7fda5b61000d7d282e4aa0042c00dd26662e4d8290b00d90c9dc6f1e45ae00dd399d9a1b10efb00d7d548d1564ac4d00dba0ff53461a1ab00cfb86cfda151df900d7d142b41b7515800d7d2b2daf39330d00d7d3a4a5954339e00d9029c5f2cb54ca00d9085b8af54990f00d90ba1cbc5cd21d00d729ea440cd41a600d786a19007355f500d7b8f3ebf78c55700d9a7b9ba986580500d728f306f518fd100db100158b60603600d77b720b00bdeac00db54b4245a7c0b700d7d44960b4c959000db97c9a8553af5900d90db5b8ad83eba00dbb014603ddac9100d7d7c008626f9a800db09949cb421ae400cfdc7bbe2f53273⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨739,65538,0xd7b946385bf2b9c00d7bc17499c5c3e40000000000000000000d74ed8c93d7324000d75b1612c9dd9cd0000000000000000000d32b5ac4583c88900d3dd7d5037f5a8f00dd05f0c82bff28d00d7d9ad4c01e14de00dd0be8fbdc5282e00d7df5a6796840a400dd02f9023b30c9200d7be04165a765c500dbc46f4c2ed1ffe00d762f54da689e6300db2d302b43b490c00d52fb830a17304200d3ea54967ac6a0900cb98fa770d07ef70000000000000000000d7bd22cac679aac00d7bff67ca97075e0000000000000000000d7524944849809e00d75e91c6cdf581c0000000000000000000d3335f53d7bc4ba00d3e6444c8173c1500db6ebe1db6aa08200d7dd4eaf7d28ad600db77e8e4a1253cd00d7e336dc87a834e00db6c360270812d700d7c1e513aa8946c00db3f310b962409300d76678209a6536100d9a8cbb68c4f4df00d534572d746b8fd00d348e26c4396df000cb627ddb8303f4f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨395,72224,0xd5e873f81805fee000000000000000000000000000000000000d51c0ad0cd234ee000000000000000000000000000000000000cfa2081702bb1cd00dbb6caae60a865800d77a6a25ac8f5a100db818fecc224d3900d746294f6d8301200db3674fa1f4c17000d5ec7d127a2983300d9b0fdae633969700d528f408fffdf4300d7a8ed85fcf355f00d151b95c14b3acd00cfe1e88e3508f6b00c720ea44c37b970000000000000000000000000000000000000d5ef35efce0fe46000000000000000000000000000000000000d52024ff934cc1a000000000000000000000000000000000000cfa40c28512192f00db3611ac5e82b0000d77f2899a24341f00db117562ed3cf2900d74a6cf7c889ee900d9b9e2dd9928c3900d5f347595d2a01900d935b8b261bf3a200d52d28a484c0bd100d730e0a98a5125600d153ea8a021cb1300cf4ae4ab6646e1100c71348b17ee0769⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨501,79610,0xd9545beb8a01c8000d59419dcb73624a00d90e97d4237c1ec00d53780777d2247900d781603ef7056da00d3954fe58ff690a00d5cf7d572f3439800d1915c06d681c4600d36f753960ed28900cd2b565e021d33d00cb13bfe878ea4b800c1b9ef0882dceee⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨569,85434,0xd10062258393db000d1078df9307277f00d10c43b124ac5d500cd652af8a43388400cd9dec2e4609f5300cdbe42b9e26950d3ac539969ac6f4dbd00c7e8b5c12903cbb00c95104599e1e2e900d7978d875362f1b00d349e39cd5e2aec00d72a998d31232fa00d1d401fcc0b72ae00d58006d00b44b6500d10f7923d3ee69d00d393dc018afe67900cdd2c7fe7fd131000d105ac7474639c600c989ba16bec8bab00c746eba0f1e47af00bde92079aa36eb100d1011d7b19012b600d108494ec5dfc8700d10cff06ba19adb00cd66aa546f473bf00cd9f6b8a111da8d00cdbfc215ad7d0473ac54450879cdeafd00c7ec25aa39434b900c952bc4e263dee900d7235d8bbec10f200d34aa86f1cdefd700d5ad60a7b5bac0e00d1d523b282a4d3200d51576a32874a7000d1103479695bba400d32685e0cc603b700cdd4475a4ae4e4b00cf85509a282672000c98b720b46e87ac00c5dde57a0c0381600bdee420b9f3fda2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨651,89660,0xcd3de50918760e500cd468f2aee710f30000000000000000000c9b7149c7950fde00c9f9931243c33df0000000000000000000c1caad62005bd1100c526c761ed5107200d51ce593001578b00cfc46be3cebe82400d38d5e6abebb94700cf30b5caa363c5f00d1e44faab551e0f00cd4c951c8ee44c800cfe8d0a9d47954e00cb12ecb1cbf03fe00cd4495bdd96b50500c5bd63ec0136bac00c37838148c5ff9300bb11dd3c80bdf5d0000000000000000000cd3fc071305b38400cd486ee80a531de0000000000000000000c9ba6bcf7def6d700c9fd0901326fc7b0000000000000000000c1d8a2646024f5f00c52a3067ced704f00d398be1571b4dd000cfc6a9a279aa89500d31ec2a8b428d7f00cf324950d4347b700d15f0766025271a00cd4e77cd3b62b0000cf64fdb12a2ec6f00cb14b1699c65e3800cbdfd711c98c5fc00c5c11fe15fa7e5b00c315e71afd279c600bb13f892455b88c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨693,92018,0xc982241974e6363000000000000000000000000000000000000c714e3c89428c4b000000000000000000000000000000000000bf6b356061193db00d1698109a09237b00cd1c03ce9603cd700cfeb771c2bbbc1e00cb74a2af28f34cc00cf237cd1039077d00c98a97628daeb8500cd1eaabce0c0b7200c737ed9aff09b3d00c96fb9eb198e00e00c1966f0e57e82b900bf9e4fab1582acb00b5f203248359c01000000000000000000000000000000000000c985993e3563126000000000000000000000000000000000000c717e7ca926162b000000000000000000000000000000000000bf75d90f970780e00d103cd95e4c6aac00cd1e3cb8d1849b400cf63553e2613bfb00cb77ad14df91cbb00cda737ef2d211cd00c98e15bd490e4dd00cba32ebec8b7eca00c73b12663d9f48400c90fdc65d774e7400c19c5275c31a8c000bf339c185e2fd6000b5f8b454b4c24d9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨754,93586,0xcd38bf88c29290d00c956d3f0df5927800cba3dca07627f1600c7b89a71610bee500c9e6c98e9c296ea00c5c25c21256133000c7cc8ac323bff3100c345f02fd286ba000c50c9602a0f6a5b00bd1d4532432b96d00bb2087e0b75619500b160f1f8358d6a4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨565,95474,0xc1b7b80a32477bd00c1c7a7c617a878300c1d21f39f3fabff00bddd455ffe7a86800bf1cb9a60014bd700bf36fc8911228c33ab562b02efc3bc0500b7e66545972b41900b94b81573d0530100c9f7bcc745d3a4b00c585c15feb4ebb900c947cfa753d50b900c3e63ebdc59b7b900c76b8c949eedf2400c1d940b82fa02ef00c53f08708961fee00bf47a6a36faa7b100c13a42b6720773c00b9818cd5112af3400b75047f942ab84200adcb1c90c73740e00c1bf1742e230cc400c1cf06fec791c8a00c1d97e72a3e410800bde98652ae37cf700bf22da1f57f361f00bf3d1d02690130a3ab59ca983d3c355900b7f8f170d7ef25400b954c76cdd6721d00cd3a9ee3e5d8a3c00c58ae9108d13c4700cb997bdbbc2ff7c00c3ecea24491738000c9c620330626aab00c1e09ff0df897f700c78e84c2d31c71200bf4dc71cc7891f900c3888ea576a05f300b98ad2eab18ce5200b9a41067d4cfcfd00adea892d0260001⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨849,97140,0xbdcd79fa1312fed00bdddb97a2e5535b0000000000000000000bb02a1473d215d200bb3481bddceabfa0000000000000000000b3007ec7b41354500b52cc7466ce5ce300c70fbb567ade2e300c1a1710d11adbac00c55badb05ed3c2f00bfffa7ea0efa82c00c37b863b18a5b6e00bde90fa44f7ae6a00c14e62e5d45cacb00bb55d890d962c3700bd6dd58f6a7de7f00b5be423422c6c3700b382b097bc5142a00ab0c771a7efc5180000000000000000000bdde330f1bad59e00bdee9e33879ec330000000000000000000bb10abb5146084300bb4309ea80f3a42000000000000000003ab356e234579439f00b5493bb09187b0500c9536ebb1eaad9100c1ad4a90eac4a5600c7b24d0e77f3f5700c1078da40f8109d00c5da14c481e1c0500bdfa121948623e700c3a1b279a72d63a00bb64b0889e0502800bfc8faec8dbe16600b5dc76278c59b9900b5e308270a3461900ab488bb31b0b43d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨974,97767,0xb9f14ccc9fab2ab000000000000000000000000000000000000b733994b06f2774000000000000000000000000000000000000af909723e80109300c31d70645adb64800bdb54c9983805f300c16b7690d54ee9b00bd0afdceb589e5900bf8c883b0eabef600b9ff0661a57c7cb00bd60fe049ca02e600b76490ad4e1da8f00b990ff252d70d2800b1a3222cebda7c300afabef879be5b0900a5f9da67d7eefd9000000000000000000000000000000000000bb0789ea76c88de000000000000000000000000000000000000b74dc95b0e36875000000000000000000000000000000000000b10c05bcf2647d500c5648e0cdb9e5d800bdc9c7fa43e4fb300c3c604b31af3fab00bd187f2103b17d000c1ef538c056bb5900bb0e91195d457ee00bfb8f04e32c5f6f00b77fd1e0f59444400bbf4e736a8ab16700b1de5f7f6a2824800b30b46e68e9a81400a74dc995fafaf8a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1197,97924,0xc1744f06102aae900b9e85373626e5c700bfd9366a3843c1f00b92b61fd71c532800bf011d44dd881ce00b720254b03b7b2600bbc326def3182ae00b38978eb1b531b200b7e634c8b876ec800ad9af0874754be900adf4bd8a5ec0b4300a320ce867902d51⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨697,120746,0xb51f31d0c38e7ec00b52b15e10188e4000b532e521facfede00affd4b4dbeda48600b12f931264ce4aa00b14b73e2a23350f3aa755ac3a2c0643900a9cae07d0a1e83500ab39ca03c676cca00bf6f10d71185c3300b9a3764d6f2db2c00bd7a24b04411f4500b79c90f4e0a0eea00bb4907abb4f4a3200b5383736017729e00b7cb1e8c00f92d300b15d24a6b3b86aa00b37ee26aaf25a1e00ab6d6994ffbd5f200a964e0a03e51cc7009f589063c80896a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,117476,0xb1205f61d73447c00b12b8cd8480bb8e0000000000000000000ad1354ace140c6c00ad48625b7f2bc310000000000000000000a3cd103ed1b124800a712a5e5918d59b00bb52ae5e2fec8a300b5815398bbaeaae00b96694a8bece70200b38639038b8961100b743410f6f68eaa00b1335d51faf4ff800b3dccad1779581500ad6bd7d83eb2ec500afc11b791beb80b00a79d11f3e63be0a00a57d8041b4321c7009b7ac076f4528db⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,115466,0xad31d736974492f000000000000000000000000000000000000a944bba94d994c0000000000000000000000000000000000000a158a13aa004b4900b74997b3bac7c0900b17738fae1b856a00b563a16dd1f8afb00af843175cc3bf1000b348ece2ca7d77600ad3ad2fcecaf97800aff41f1e3c1b27100a978d465e1b7ce200abe86cc041d289f00a375dee8468db1400a19a647684d2b2700975667c31f9925f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨348,114499,0xb34f7445faa011000ad7c67497f81a2f00b16cb706300e83200ab8c82bddc7d7d300af52fcfd78c9d0a00a941da099a27b2f00abfd390f3d27b5000a56bbe9816305b500a7d22a409b8d385009dff18a1a29f25a009d793d601e12bc40091db0e83dea0176⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,115166,0xa525aba50d2389900a5310f3eb2a55fd00a5388a20b23bfe200a103217c094701d00a13691084b8be5600a153dfb8b7448aa3a97286862fbcc62b0099abbb10b285442009b24f8dac617b2400af5b51c64a714ee00a985a46eada7a3d00ad75ee842289d1900a790d1ef7fe5e5b00ab5431fc849f98400a53da2b97c270ad00a7e7ec7370dcc0c00a16678a8b704f1300a388c4c0e66fe9c009b5562d50982ae800993db8772883ce0008f387659715db23⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,116139,0xa129aaa6660900b00a134cd714a0b94600000000000000000009d11cb16dacf55d009d48e124273a89c000000000000000000093b0eaf58fb25f80097035fc9efc400100ab60e3de23e3e4700a58796345b126e700a9792c05972af7000a39032848c304a400a75649aa0589ef300a13c947f3ccc67a00a3f4642311a2a2e009d6db85ea0f290c009fc32a638274252009784f1a918fb8e50095768756379f551008b65e4bfb5740ba⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨283,116357,0x9d3946664b87d7d000000000000000000000000000000000000993f827a46bfebe0000000000000000000000000000000000009149fda5e24eced00a7664cfe4352e2300a18adaee0634a3200a57ef3fafa6cd62009f9434ca9d4ac6800a35d7608053a3dc009d42636bb43c8fa00a1037bb98b2c382009974fcca3c901d5009be7cb39a6aca6c009363ee41cfd4d25009198a345102ec4200874881e68943324⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116457,0xa36ffdaafc82f85009d92a709faefd9000a188e18f141b6d4009b9bb9056ce63bb009f657ff0ea058080099465ded77c53e3009d059b7b859681a00956513187d69a240097d1924e56d7cee008ded17fd9907186008d6c3442fc320c70081c1fee10375685⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117210,0x952b0b6d585056000953619de085531d00953d7ac2c3be8eb009109058138509ff009139b8e7781843b00915540fb926befd00874c367168cea590089c2350399e6ada008b2845f474e16cc009f778b463de032c009999cee348f0f57009d8d0ccf417b56100979dad17bb0216a009b62b1bf2046c1d0095425da52d832710097f3439f78f61b70091668e5b7d792f200938f0c9ff60afc8008b55698e5527ee10089310fb7ca694bb007f379bb668a2bc4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117636,0x912fc2244cdc1e400913aba286dd100400000000000000000008d1b902f2b7d92d008d50f61305cd2cf000000000000000000083d5d8cd20dbceb0087188a1fff9975d009b74f8ad73088b00095965da4729bf57009989b32d977f1a500939a2c69942169a009761a3ab1c3f4ec0091424936489e09400950076880d984a4008d7413f09adb601008fd034353bbf4f5008794043430cad2d008574fa8aae9334a007b7334e65488b15⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117112,0x8d3b3f85f5eb62100000000000000000000000000000000000089430b1407a2411000000000000000000000000000000000000812635a22b7d27c00976f9764cf4590c009190a6fa01ee5a800958611729ba6157008f974eddd31d75c0093623d6cee2cde5008d4428128c0daca0091064adc5d87cd30089779499eb12b7a008bee0f579266a5b008365e702d39526d008104db0c80cb9fb00713640c3eac3ca2⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116697,0x9368e26c8de5500008d8973e423d493e00917fd8b2859abea008b90ca01b341822008f5c2b14d6d34d600893cbe0bb510cc1008bfadb98dd10e300085563251024fbf10087b8825e603559a007d5f54998b1d8ae0077011dba6db82a10067d93657d523e66⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117577,0x85052a568c461b2008513cf65783840000851c1a2015a001f007f871100686eb74007ffba84e51e4ac500811a8758c42320f0073b67f63a4942fd007909fa71543b9e300796bea4c0dc95d5008f5f80cdb91c22c00897df97692f75a9008d7121206ecdc7600877e5f5848e53d1008b44859b7d4cf95008521c082812d58e0087b9162595715c700812ca8f32734f76008336bfbec00e9f80079a5d09ddb333b0006bf072ad19086c100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119123,0x7fde7e9c75fba95007ff73ea591a5c4300000000000000000007b627421a1753b5007bd17351a857a8700000000000000000006f4a4b84afb384d00751244bcbe5e4dc008b494ce34d084cb008563d3e3233f2ce00895500cb528b88a00835ebb67a77c8030087270f0c437a20c008103d27a3734ddb00839057af9bc8236007d0aec6f8612bdd007f37454ed76d6240075b30d632c622680000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120090,0x7bbe79559b09ac1000000000000000000000000000000000000776e79a7c4459240000000000000000000000000000000000006b54970245029ec00872c7f0691ded4f0081438f86ffcaef7008534cf534c75a45007f3c7f68c29be66008309791b0bbfead007bd0d164ac66df6007f68f6e987c8ae00077d19a5093be113007b263be413b34b6007147e1b72bcb2c50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120771,0x830e0a00a2e0271007d220bf3f5814ab008113a3b11824468007b19735f649b01c007dd44a45124d30700779508391a2301a007b3556ef11cb73200736a446617133130075d02baf073bd340067972ad9733ec940000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9816784844982715136838919962267814664142841261822262070664882

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
