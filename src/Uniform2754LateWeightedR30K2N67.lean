import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,67,30⟩
def factors := Factors.ofNum 4263 5128 4421

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3421b108878dfe00d3421b108878dfe0000000000000000000d5421b108878dfe00d5421b108878dfe0000000000000000000d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨46,65538,0xd5d4d88bf1688c5000000000000000000000000000000000000d731950179c8e57000000000000000000000000000000000000d7654dec9d024a400d9109f04b81f8ba00d508ec3c5bb6dc000d96be4928d9860500d561c2f7dc211a300d9e53d8e6bac7bf00d5d55a41ce9eaf700db42bc06f62035c00d73337d90f66b9900dba5a51ec3bb23400d7716dedc91bda600dbc43ef9d1b885100d30b844987cbe0e000000000000000000000000000000000000d720b1fef268083000000000000000000000000000000000000d7781615d633585000000000000000000000000000000000000d7b68b5e878efc600d5745ec408ebcbf00d5467300185132a00d5f0fe4e01d174800d5b3d180abd3b4f00d74b38beb04074c00d72103310a212bb00d7b8017bfc9960e00d77a2274bd0370700d91d8a926e256f500d7c5b96fff44fd400d91ede8ee53f88c00d31f5c66acc36dd⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨137,65538,0xd79f057f9531c9000d75664ac8d8006700d7c3f6fcfe40a1400d771fc270535afb00d7d99837b36296500d778c86a2f7b0bf00d7cd90cebb1e39c00d7565fb8735240a00d76d7a987daf3db00d580f944afef61c00d392a320f8d550a00cfb56b1c14f4132⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,68863,0xd5f743274976ab100d5fdedc27565a5e00d701274e0abf8a600d535a911f65a13900d54dde094e0ab7300d55ba8fbaea5d5300cf96281b5ca56fc00d1a6a5b94c44a8300d30ee8cafe957ee00db89f9ddf582a9e00d7590cd003bb35800db6d3058691f12e00d73b1e0a3890ed100db3b5c1bf0717b300d702a51e621933900d9e5211e262aed600d564699868e17ac00d91df3e9b81323900d333605360b288a00d3a47402e840d3a00c9bae30023cefe100d5f3ccefe5a63af00d5fa778b119535c00d5fed864b1aea4a00d53304bf761855a00d54b39b6cdc8f9400d55904a92e6417400cf89a79f0bec2f400d1a0657b23e807d00d30bc8abea672eb00d912ecdf6d8750400d756e29935ee79d00d7ff26b17a89cd500d7391ca2311181900d7ba94a54b64a4500d700ea02b030fb900d755a916a3c294d00d561c545e89fbcd00d593014605878a100d33040344c8438900d111c9f6054be6800c99ea50e8949599⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨633,75944,0xd3fd0835d7cc90800d5020fb19c7b1a60000000000000000000d310c14eecb241700d3253de8ce5f6510000000000000000000cd2a86108e2bf7000cf1bb5a6907910d00db05b35217b7dbb00d5bad766b0c6e0a00d9b59ef3aea19dc00d56aef23c58985200d94f99ca2ee048b00d504812c52da54c00d7c35478500099500d332af800d0cacc00d5bcbbf1de75ea400cf86c66cefb137c00cf288a96d2ca29400c70b445084dd6ca0000000000000000000d3f500d0560496800d3fc0dbe86036a30000000000000000000d30b0645e99a3b100d31f67c37ee8e2e0000000000000000000cd12708724f0c5500cf0eb46e67baf8800d76fad1f90b106e00d5b4f4018dcc85900d73490cabfb3d1600d565df6553cfcde00d5da97f7e14bf5d00d50074dc647dce600d54077b6d98f30500d32cc826ad16c6800d33c936bf8deab700cf792e60484e67900cb973067f74838c00c5ab0ffccd23a87⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨494,81095,0xd1afc08aaf7f965000000000000000000000000000000000000cfa4d9b2690cbbc000000000000000000000000000000000000c9f9f452e00e44a00d90b119eed1cd8800d3b927eb7a6f80e00d7a0c7ce30b1b1000d34ff41027a04ae00d725cd3cf50ae1d00d1b52b99c7bdb7d00d563a9721d70ace00cfc16f4b7ce0fe500d32c21b9beda28d00cbb0cf0202c640d00cb6c529f670298400c3118df98bf853e000000000000000000000000000000000000d1a32b0fb441904000000000000000000000000000000000000cf93eea794fbaf4000000000000000000000000000000000000c9bc65b26f1d98600d578e76083e8c4400d3af227154f679c00d527637df4a7f1900d347a654c99bc6e00d3a1d49b42f60ef00d1a883e4d17f9eb00d1fc834ae22206400cfb02627d9bede700cfaf3beae5a5cf600cb8eac80077eb6400c7f954bc18eacb600c1af8b6d8583a00⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨415,85301,0xd3435c0b8ea01d200d164b53efc5fcc700d1e0b60fd74150400cffe5b506dbb19800d13d7d8612a67f900cf2ee958f6e30d200cf60faa77250d1c00cd0d88cba20cc7600cd0396b5b0acc4f00c764bb630b57ed500c52623f3ca83c9500bd78cbde7dd2528⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨284,89077,0xcb6c2917cf8e68600cb76e11dfeb472c00cb7deb5051d051200c7e527aaafc5f4e00c918b0f982b3bd000c92e6875ec46a4d84c1299852c6b2ba900c35574b52952a4500c3c3e2823d45a2f00d345d0fff9c86a100cf034954511068900d1c97b185353ebd00cd5fa11f5d7ff3b00d1184adc8f0e00d00cb82b72361a40ae00cf183ef061573fe00c93c304fa386d3200cb5a8b3d598bcfb00c503bbee5f8599e00c349ba541506c7f00bb1a379dcd25e7800cb6d0f5f80234a500cb77c765af4954c00cb7ed198026533100c7e6da8c3a2e97800c9198a6a47e80e600c92f41e6b17af6484c12eeb7bfcd8d9700c3573879e37b4b500c3c5a646f76e4a000d1a04dfccd91fbd00cf03d4dc9e93a1500d12604b4f9c977500cd6060c8bf7797d00cf6a1953661104600cb839d6b1238ecd00cd6d9cec593ec5e00c93d09c068bb24800c9cdebaa5a012fd00c5049dd0bc99ed700c1b35f03d260a2000bb1cf820c0ddbbb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨393,91820,0xc7c553085d6556600c7d1d5aba8a93160000000000000000000c539a790134bbe200c56686e1f95a4220000000000000000000bf021f1a93c703400bfe15806da848b400cfaeadca18656a200cb528d7852551e700cf257a3112b4d7b00c9bd3842f75f1d500cd5d55ba6e1e66a00c7da898fbadfeb900cb5a25819c6902a00c58465e8cd7788b00c7cd9eaac35d05f00c14f27219f88d0400bfd89afe2558b5e00b783d5ee3dee5560000000000000000000c7c735bb3f1120b00c7d3bdb1cb383ee0000000000000000000c53ae54fb06bf7d00c567d61042566c30000000000000000000bdfe5b01290c71d00bfe20a5c2412b3200cf13bc1d5eaac8700cb53f911f9a1e1200cd7a10fd1e8db9000c9bf0f843b0252900cbc3f8a9a5e50c000c7dc7536a3f356a00c9c33d5983e5fb100c585c026f05bd7100c730756bd98588200c14faae10e0791a00bf3a62db0eb936500b7660a03b786fa2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨469,92954,0xc51e6c350a3819c000000000000000000000000000000000000c1ac5c3b9e3f379000000000000000000000000000000000000bbc05da8ff6657e00cd0e958beb4f1dd00c7a746777071a9900cb6cf861ab22e5700c713b733493c0c900c9af9f3a3f292d200c5247a813449d5500c7acc9ce39f518300c1dc88700ff446e00c522334224c40d900bd7670b92b4884c00bd2bb8bf6872b1800b3c10ecf1721197000000000000000000000000000000000000c525e7bda045dad000000000000000000000000000000000000c1b94deccaac377000000000000000000000000000000000000bbd5466e1847bc900cf30abe2cbb3d5400c7b1ad164961bea00cd9af2abf8f20ac00c71a74b9d793e2f00cbe5ff09559e1cf00c52bfae5fbac23700c9e2ce3a74c238800c1e996cf6c41d3000c746c23739e5c0400bd82abd16ae7f3f00bf517ac5855b24400b3b345abe39691c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨955,93356,0xcb78a494f1dbd1800c5114e3faa721ce00c9f9a8141f6960a00c362d02b960c27b00c928ea2ae1998a000c1767910f78774900c7224db59d6a19700bf28be0781079a100c3775fed6dcf6a800b9a0da47f10845a00bb8105b838e70b000b110b78416c628f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨598,98840,0xbde4c15de3668bb00bdf3b1b9ee10d2c00bdfd8174cca1b7c00bb320e25656363e00bb5f8202f62658100bb7967f80f0679e00b3b88b8db68d4c700b5bc7ddcc7d935700b7216570128df3500c7359ad2707234300c1aa49e476c05b100c5882e342fac03d00c10470daa3067f200c3b15fc144792e200bf0218572c83fd800c18cc9b4ec7a93000bb89d71a2a9a0ff00bddce7bc578f35f00b74a7e2bbe699b300b70501175e76ae300ad9bd9b5ae3ef75⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨326,99952,0xbb33b5cab45ab2a00bb3c2a2360d2c2e0000000000000000000b79cbb7ce95cc6e00b7d396da7bdbad90000000000000000000b161b5e6cf85ed900b33c22d42d4506900c38c1f6d4a82c8d00bf0b8c8cb6f95b000c1f129696564c0100bd447a9bae8604f00c112256679b879200bb420cb7844cc4200bdff6072a5d2f8400b7f810b52428a1500bb4bfc067e7370e00b3b1cbae4a2283300b36365a4092f4e500a9fcbe1ecf28249⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨382,100116,0xb7928bb8843f942000000000000000000000000000000000000b52260c8c68bbac000000000000000000000000000000000000af2fae21b6983fe00bff93329893af5200bb52501a5c0ebb200bf3d17e93f947de00b99b04ab1c4bb7200bd5f532f4940f5400b79ac090409e54f00bb4a754f4469e2c00b540919d5982dbe00b7af1aab8adfdd300afee2a8f96d4c9400afbdb1fe892880b00a72303f60079011⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,100382,0xbd46dcb7dca0fe500b7b148f3eecbbd000bb98ddc415a3e3c00b7061ead0a3b95500b9c1dc2106333e800b50333bffaf20f700b79ef1e35a593ca00b182fd147b14bd000b5001ca734518aa00abf999ede1f388000ad0275b1bfeb42b00a32a76fe0045cbe⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,101537,0xb12aaee7a0a3ba100b133daf923ddb5a00b139e11e0c37fd200ad6d76fb06155d300ada42ff6d18f99f00adc35e1783be5fb84a5e93bfa6ca6b1700a7f86cbebfa674100a94a77f79bdb70400b9a8256723a7c1800b514b8ee80678f200b905877c0bcc5ef00b3494c84951bfa700b7197de4655805600b13dfbc5161f2d600b3f585b0651a9ae00add727438d83f5c00b1232199d57c39c00a97a5cb1a2b7e8400a9316d5bafa3063009fba4993c686c55⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,102480,0xad7940835caba7a00ad83a8795501b860000000000000000000a9ea1afcbb694cb00ab15f459a7082a90000000000000000000a399bed83b11fb800a569e421bf7dcfd00b70c090d0c7200600b159acc9a2cdac300b5480f73f735a4800af98bb213d8dda200b3607eaf8bc98c400ad8ae6bc904c21c00b13fa70e87c3d4e00ab2bd5e5cbe372900ad9189d22357d3a00a5f1bae8c49cb9000a5a6466b8fa7233009d2216318e22042⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,102617,0xa9eb400e49bd0b7000000000000000000000000000000000000a7584bb602a8fe5000000000000000000000000000000000000a16318d96e5ce6300b353d65b332146b00adb2e3587ee4dbe00b1a01c39a46233a00ad0197f8d1b601c00afc144201a24ba600a9f553d8b63eada00ad9b4f42bf2b52e00a77c62593641e1400ab04c7a5a8a291200a31d70557eb501d00a30c1d9e4cf435f009950f0dcb7b94ca⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,102834,0xafb55d1c35bfdef00ab15320840f104c00af0b0288bbffead00a9474f8284d669b00ad1ea45f2c6dcb600a73bb2b5514a32c00ab01f413f0f5fda00a3cbe0791f9ea4a00a7373a6a80d8c7d009f299024c0b1057009f3ae3a3bcb7eff009561e4dde6a3c36⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨301,103894,0xa36cb0a7bc96d7600a377dc82bdfd25a00a37f32c8311168f009fb6e47ffe8559f009ff7ec09a69bc0000a10e7cc9edecc8e849927c31558e1b16009b2c697e85032e9009b88865bdefdc5e00ad1ac8460393f2400a76142e18d0a52e00ab54e38d62dba9800a59af16627d66ea00a966cb776a2ddd000a384326f8690bae00a73908b357a4d9f00a11a3e6169d12f400a3660918b7c77a0009bc0e60b56d6cd1009b7cbd78d400bc5009309cb64e4eaef3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,104692,0x9fcf6bdd9fdd25c009fdc1dd3a9d54f000000000000000000009d28f3b6bd22f62009d503c21645c42b000000000000000000095f4c5796f6e5b00097b3ac72141d7cd00a96556ee65d893600a3b9c560894ad5400a7ac4c920d9f28300a1ffa64d4275f5000a5c314755fdb4ac009fe4f3e60927baa00a391affcdab976d009d6a5aa0498c7a7009ff1ad82904b7af00992a1dc7af806b500990959dfa76fc2c008f6058e6877f058⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104688,0x9d2ff537227ae4400000000000000000000000000000000000099a49c94e25429b00000000000000000000000000000000000093b4952e788ebc000a5c6810b9aa05a600a11712bf1792ce100a510e09b847d990009f444ff1620fdd600a3213d8f13b1e95009d3621462eab28200a1046c4c99e447f0099cfebf1ec783ed009d460d1a7f988b800955a6b5b72b3cc9009553efa54ea29f6008b9e81db2929118⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104804,0xa325f3f8684e64c009d65e8012b2071a00a16054b6f6b646e009b9f0100ea02bef009f73bd9a2bc75a6009989d7487b8af2e009d496cb0125bfc900971b5507e1474740099894b1e47d762200916fb7cbe21f6b300919354cff921dc7008797d4d5e38770b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105474,0x95cf8300dd515960095dcda9df4be7ac0095e5c2069dbb977009319f94bcf80c0e0093409df30599c210093567678777d540008b754946869c2fc008d8e81e51d82bab008df8a7b52bce2dc009f78deccd83bd220099c9b1c102baff6009dbfc2ea2e434c200990675f2d3808ca009bd1ae32d796f3a0095eba785923a558009992940705529cb0093643119293e4900095cd0e694a71a95008f1dfd49694b233008dca128850e4797008533c22777dca94⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105709,0x9329bcb14b6554100933180c3a25ff9a00000000000000000008f83265529f92fc008fb2fcac9af81300000000000000000000894432b198045f8008b24ac6c6eec9b9009bd75001676e68b00971ded9abbcab10009b17f8eb04fb857009548718766a21280099253b1565d6ba1009336d2e17a8fbe300970476301d5cd2e008fd24981d11c6180093449c5823c84bc008b8670405dbfdbf008b44a5fad7528e90081a1ae7d535f065⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105130,0x8f7a64d8aa933030000000000000000000000000000000000008d04ad16d9afd0900000000000000000000000000000000000085d0bb3dfc051470099204fcadf6db7300935e0af6b0b56b40097584d4f96abf14009194b14e56f9aa000956b7cc15f5ab98008f81ece743e4f69009346001da2bea87008d1f6631e6cae46008f94bf34d1d286f00879d78da5d03ff300872159dc28239630079c82a277b22168⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105058,0x9556764d0aa831b008f9f6adae5227190093983c5ba38db85008ddebae8ed4077f0091aaf4e3c9d6703008bc06866cb085b8008f73ab054c965b4008936c16f7d65a11008ba0e2652bf4d5b0083240632d62b91b007f4f678ad7d599d00734743830ac507e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106418,0x87b70d1f01338f40087cbc89c880eb510087d785bacd81ce90083ab489abe7403100850a94c5cb63068008524a4e86d0d78a00798020530088ef2007dbf1272db853a1007f30f0d4957fe1300918d78558b37ab2008bdf89d59286c54008fd0c6261047d10008b0dace2d5ecbc0008dd390cdb4952270087df855b370c3fa008b79e92e27d182e0085351c0aa329745008765947d4a1cf7e007f61111266c615d00773d3f594f054f600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108465,0x83cd04193fddc130083e05836c6bae7500000000000000000007fc39c980af318800811738b85d9ed5e000000000000000000075215716a3e16000079cd01ba23033d6008db31a094cf3ce400890461a38881382008bf25b6e68cf31a00871e43f77bc67ab0089e9428ebfd73f00083ed2f91e4e9f420087862f9b638942b0081382ef5f87dedf0083889a29e14d840007b6c8cb66bacbc60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109811,0x7fe4d1159a8fbe60000000000000000000000000000000000007bfe32246e67a20000000000000000000000000000000000000712a5bcad63b2c90089c8f6030355d210085100a079811dca008902815d14500210083274bde4f7903e0085f50f035c9b67e007ff4b21646f5a5300838b830201f7491007d31b826172611c007f8bba42230f71b0077138fbddea52f40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110918,0x85d2ddc9bbead81008114c07d2e02a70008504e51015dc2f5007f2816e7c02e7d40081ef0f5d8b1a0b1007be637e134fc8af007f751795c109950007906fd74d6f1a7f007b44bb4c2c9bfa5006d64ae49ca823290000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 286727139552928339754569097623823271058105501751080522604326395

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
